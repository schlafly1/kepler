/-
Sample port: the reduction `ARDBZYE` (`local/ARDBZYE.hl`), with the deformation of a minimizer
(`CUXVZOZ`, `local/CUXVZOZ.hl`) for quadrilaterals, not as in Flyspeck.

* `QuadOK a b c d`: four points of the annulus with edges in `[2, 2.52]`, diagonals at least `3`
  and nonnegative triple products, that is, a configuration of `scs_4I2` (`QuadOK.mem_4I2`,
  `quadOK_of_BBs`).  It is strictly convex (`QuadOK.strict`).
* `quad_edge_min`: in a quadrilateral that minimizes `tauS`, a node whose diagonal is more than
  `3` has its edges of length `2`.  Otherwise the node moves nearer to a neighbour
  (`exists_move`), the quadrilateral remains a configuration, and `tauS` changes by `taum` of
  one simplex, which becomes smaller (`taum_edge_decr`).
* `ARDBZYE`: a minimizer of `scs_4I2` has its edges `2` or both its diagonals `3`.

Flyspeck first proves that a minimizer is generic and has an edge of length `2` (`RRCWNSJ`,
`JCYFMRP`, `JLXFDMJ`); for these quadrilaterals this is not needed, as each of them is strictly
convex and each node can move.
-/
import KeplerSample.DeformStrict
import KeplerSample.ArrowCut

namespace Kepler.Sample
open Set Function Real Filter Topology

local notation "s8" => Flyspeck.sqrt8

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- A configuration of `scs_4I2`, as four points. -/
structure QuadOK (a b c d : Space) : Prop where
  na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25
  nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25
  nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25
  nd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 63 / 25
  eab : 2 ≤ dist a b ∧ dist a b ≤ 63 / 25
  ebc : 2 ≤ dist b c ∧ dist b c ≤ 63 / 25
  ecd : 2 ≤ dist c d ∧ dist c d ≤ 63 / 25
  eda : 2 ≤ dist d a ∧ dist d a ≤ 63 / 25
  dac : 3 ≤ dist a c
  dbd : 3 ≤ dist b d
  t1 : 0 ≤ triple a b c
  t2 : 0 ≤ triple b c d
  t3 : 0 ≤ triple c d a
  t4 : 0 ≤ triple d a b

/-- `tauS` of four points. -/
noncomputable def tauQ (a b c d : Space) : ℝ := tauS 4 (quad4 a b c d)

section
variable {a b c d : Space}

theorem QuadOK.rot (h : QuadOK a b c d) : QuadOK b c d a :=
  ⟨h.nb, h.nc, h.nd, h.na, h.ebc, h.ecd, h.eda, h.eab, h.dbd, by rw [dist_comm]; exact h.dac,
    h.t2, h.t3, h.t4, h.t1⟩

theorem QuadOK.refl (h : QuadOK a b c d) : QuadOK (-b) (-a) (-d) (-c) where
  na := by rw [norm_neg]; exact h.nb
  nb := by rw [norm_neg]; exact h.na
  nc := by rw [norm_neg]; exact h.nd
  nd := by rw [norm_neg]; exact h.nc
  eab := by rw [dist_neg_neg, dist_comm]; exact h.eab
  ebc := by rw [dist_neg_neg, dist_comm]; exact h.eda
  ecd := by rw [dist_neg_neg, dist_comm]; exact h.ecd
  eda := by rw [dist_neg_neg, dist_comm]; exact h.ebc
  dac := by rw [dist_neg_neg]; exact h.dbd
  dbd := by rw [dist_neg_neg]; exact h.dac
  t1 := by
    have : triple (-b) (-a) (-d) = triple d a b := by cr
    rw [this]; exact h.t4
  t2 := by
    have : triple (-a) (-d) (-c) = triple c d a := by cr
    rw [this]; exact h.t3
  t3 := by
    have : triple (-d) (-c) (-b) = triple b c d := by cr
    rw [this]; exact h.t2
  t4 := by
    have : triple (-c) (-b) (-a) = triple a b c := by cr
    rw [this]; exact h.t1

theorem tauQ_rot (a b c d : Space) : tauQ a b c d = tauQ b c d a := tauS_quad4_rot a b c d

theorem tauQ_refl (a b c d : Space) : tauQ (-b) (-a) (-d) (-c) = tauQ a b c d := by
  unfold tauQ
  rw [tauS_quad4, tauS_quad4]
  simp only [norm_neg, dihV_neg]
  rw [dihV_swap b a c, dihV_swap a d b, dihV_swap d c a, dihV_swap c b d]
  ring

/-- `SCS_4I2_STRAIGHT`: the quadrilateral is strictly convex. -/
theorem QuadOK.strict (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : QuadOK a b c d) :
    0 < triple a b c := by
  have hb : b ≠ 0 := by
    rintro rfl
    have := h.nb.1
    rw [norm_zero] at this
    linarith
  have c1 : dist b a = dist a b := dist_comm _ _
  have c2 : dist c b = dist b c := dist_comm _ _
  have c3 : dist a d = dist d a := dist_comm _ _
  have c4 : dist c a = dist a c := dist_comm _ _
  refine quad_strict hb h.t1 h.t2 h.t4
    (ear_inner_pos tm h.nb h.na h.nd (by rw [c3]; exact h.eda) (by rw [c1]; exact h.eab) h.dbd)
    (ear_inner_pos tm h.nb h.nc h.nd h.ecd h.ebc h.dbd)
    (ear_inner_pos tm h.na h.nb h.nc h.ebc h.eab h.dac)
    (ear_inner_pos tm h.nc h.nb h.na (by rw [c1]; exact h.eab) (by rw [c2]; exact h.ebc)
      (by rw [c4]; exact h.dac))

theorem QuadOK.poly (h : QuadOK a b c d) : PolyCond 4 (quad4 a b c d) := by
  have c1 : dist b a = dist a b := dist_comm _ _
  have c2 : dist c b = dist b c := dist_comm _ _
  have c3 : dist d c = dist c d := dist_comm _ _
  have c4 : dist a d = dist d a := dist_comm _ _
  have c5 : dist c a = dist a c := dist_comm _ _
  have c6 : dist d b = dist b d := dist_comm _ _
  have r1 : triple a b d = triple d a b := by cr
  have r2 : triple b c a = triple a b c := by cr
  have r3 : triple c d b = triple b c d := by cr
  have r4 : triple d a c = triple c d a := by cr
  have q1 := h.eab; have q2 := h.ebc; have q3 := h.ecd; have q4 := h.eda
  have q5 := h.dac; have q6 := h.dbd
  have p1 := h.t1; have p2 := h.t2; have p3 := h.t3; have p4 := h.t4
  have hm : ∀ i : ℕ, i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := fun i => by omega
  refine ⟨quad4_periodic a b c d, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold quad4
    split_ifs
    · exact mem_annulus h.na.1 (by rw [two_h0_eq']; exact h.na.2)
    · exact mem_annulus h.nb.1 (by rw [two_h0_eq']; exact h.nb.2)
    · exact mem_annulus h.nc.1 (by rw [two_h0_eq']; exact h.nc.2)
    · exact mem_annulus h.nd.1 (by rw [two_h0_eq']; exact h.nd.2)
  · intro i j hij
    rcases hm i with hi | hi | hi | hi <;> rcases hm j with hj | hj | hj | hj <;>
      first
      | (exfalso; omega)
      | (simp only [quad4, hi, hj]; norm_num; linarith)
  · intro i
    rcases hm i with hi | hi | hi | hi
    · have hi' : (i + 1) % 4 = 1 := by omega
      simp only [quad4, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 4 = 2 := by omega
      simp only [quad4, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 4 = 3 := by omega
      simp only [quad4, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 4 = 0 := by omega
      simp only [quad4, hi, hi']; norm_num; linarith
  · intro i j
    rcases hm i with hi | hi | hi | hi
    · have hi' : (i + 1) % 4 = 1 := by omega
      rcases hm j with hj | hj | hj | hj <;>
        simp only [quad4, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 4 = 2 := by omega
      rcases hm j with hj | hj | hj | hj <;>
        simp only [quad4, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 4 = 3 := by omega
      rcases hm j with hj | hj | hj | hj <;>
        simp only [quad4, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 4 = 0 := by omega
      rcases hm j with hj | hj | hj | hj <;>
        simp only [quad4, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith

theorem QuadOK.mem_4I2 (h : QuadOK a b c d) : quad4 a b c d ∈ scs_4I2.BBs := by
  have c1 : dist b a = dist a b := dist_comm _ _
  have c2 : dist c b = dist b c := dist_comm _ _
  have c3 : dist d c = dist c d := dist_comm _ _
  have c4 : dist a d = dist d a := dist_comm _ _
  have c5 : dist c a = dist a c := dist_comm _ _
  have c6 : dist d b = dist b d := dist_comm _ _
  have q1 := h.eab; have q2 := h.ebc; have q3 := h.ecd; have q4 := h.eda
  have q5 := h.dac; have q6 := h.dbd
  have u5 : dist a c ≤ 6 := by
    have := dist_le_norm_add_norm a c
    linarith [h.na.2, h.nc.2]
  have u6 : dist b d ≤ 6 := by
    have := dist_le_norm_add_norm b d
    linarith [h.nb.2, h.nd.2]
  have hh := two_h0_eq'
  unfold scs_4I2
  refine mem_BBs_poly (by norm_num) h.poly (periodic2_csAdj _ _ _) (periodic2_csAdj _ _ _) ?_
  intro i hi j hj
  interval_cases i <;> interval_cases j <;> simp [csAdj, quad4, c1, c2, c3, c4, c5, c6] <;>
    first
    | done
    | linarith
    | (constructor <;> linarith)

theorem tauQ_slice (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : QuadOK a b c d) :
    tauQ a b c d = tau3 a b c + tau3 c d a := by
  have hT := h.strict tm
  have hz : ¬ Collinear ℝ {0, a, c} :=
    not_collinear_of_triple (c := b) (by rw [triple_swap]; exact neg_ne_zero.2 hT.ne')
  have := quad_slice_02 h.poly (by simpa [quad4] using hz)
  simpa [quad4, tauQ] using this

end

theorem two_h0_q : (2 : ℝ) * h0 = 63 / 25 := by
  unfold h0
  norm_num

/-- A configuration of `scs_4I2` is a quadrilateral `QuadOK`. -/
theorem quadOK_of_BBs {vv : ℕ → Space} (hvv : vv ∈ scs_4I2.BBs) :
    QuadOK (vv 0) (vv 1) (vv 2) (vv 3) ∧ vv = quad4 (vv 0) (vv 1) (vv 2) (vv 3) := by
  have hP := poly_of_BBs isScs_4I2 (by norm_num) hvv
  unfold scs_4I2 at hvv
  have H := BBs_dist hvv
  have h01 := H 0 1
  have h12 := H 1 2
  have h23 := H 2 3
  have h30 := H 3 0
  have h02 := H 0 2
  have h13 := H 1 3
  simp [csAdj] at h01 h12 h23 h30 h02 h13
  rw [two_h0_q] at h01 h12 h23 h30
  have nn : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25 := by
    intro i
    have := annulus_norm (hP.2.1 i)
    exact ⟨this.1, by linarith [this.2]⟩
  have p4 : vv 4 = vv 0 := hP.1 0
  have t4 := hP.2.2.2.2 3 1
  rw [show (3 : ℕ) + 1 = 4 from rfl, p4] at t4
  refine ⟨⟨nn 0, nn 1, nn 2, nn 3, h01, h12, h23, h30, h02.1, h13.1, hP.2.2.2.2 0 2,
    hP.2.2.2.2 1 3, hP.2.2.2.2 2 0, t4⟩, ?_⟩
  funext i
  rw [periodic_mod hP.1 i]
  have hm : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> simp [quad4, h]

theorem ev_lt {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (h : c < f 0) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), c < f θ :=
  hf.continuousAt.eventually (lt_mem_nhds h)

theorem continuous_triple3 :
    Continuous fun p : Space × Space × Space => triple p.1 p.2.1 p.2.2 := by
  simp only [triple_coord]
  fun_prop

/-- `CUXVZOZ` for quadrilaterals: at a node whose diagonal is more than `3`, an edge of a
minimizer has length `2`. -/
theorem quad_edge_min (tm : Flyspeck.P_main_nonlinear_terminal_v11) {a b c d : Space}
    (h : QuadOK a b c d)
    (hmin : ∀ a' b' c' d', QuadOK a' b' c' d' → tauQ a b c d ≤ tauQ a' b' c' d')
    (hdiag : 3 < dist b d) : dist b c = 2 := by
  by_contra hne
  have hbc : 2 < dist b c := lt_of_le_of_ne h.ebc.1 (Ne.symm hne)
  have T1 := h.strict tm
  have T2 := h.rot.strict tm
  have T4 := h.rot.rot.rot.strict tm
  have ha : a ≠ 0 := by
    rintro rfl
    have := h.na.1
    rw [norm_zero] at this
    linarith
  have hT' : triple a c b ≠ 0 := by rw [triple_swap]; exact neg_ne_zero.2 T1.ne'
  obtain ⟨γ, hγ, γ0, γn, γa, γf⟩ := exists_move ha T1.ne'
  have hd : 0 < FS.delta_x (‖a‖ * ‖a‖) (‖c‖ * ‖c‖) (‖b‖ * ‖b‖) (dist c b * dist c b)
      (dist a b * dist a b) (dist a c * dist a c) := by
    have e := delta_x_triple a c b
    simp only [sq] at e
    rw [e]
    have := mul_self_pos.2 hT'
    linarith
  have cb : dist c b = dist b c := dist_comm _ _
  obtain ⟨ε, hε, Hε⟩ := taum_edge_decr tm h.na h.nc h.nb (by rw [cb]; exact h.ebc)
    ⟨h.eab.1, by linarith [h.eab.2]⟩ h.dac hd
  have E1 : ∀ᶠ θ in 𝓝 (0 : ℝ), 2 < dist (γ θ) c :=
    ev_lt (hγ.dist continuous_const) (by show 2 < dist (γ 0) c; rw [γ0]; exact hbc)
  have E2 : ∀ᶠ θ in 𝓝 (0 : ℝ), 3 < dist (γ θ) d :=
    ev_lt (hγ.dist continuous_const) (by show 3 < dist (γ 0) d; rw [γ0]; exact hdiag)
  have E3 : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < triple a (γ θ) c :=
    ev_lt (continuous_triple3.comp (continuous_const.prodMk (hγ.prodMk continuous_const)))
      (by show 0 < triple a (γ 0) c; rw [γ0]; exact T1)
  have E4 : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < triple (γ θ) c d :=
    ev_lt (continuous_triple3.comp (hγ.prodMk (continuous_const.prodMk continuous_const)))
      (by show 0 < triple (γ 0) c d; rw [γ0]; exact T2)
  have E5 : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < triple d a (γ θ) :=
    ev_lt (continuous_triple3.comp (continuous_const.prodMk (continuous_const.prodMk hγ)))
      (by show 0 < triple d a (γ 0); rw [γ0]; exact T4)
  have E6 : ∀ᶠ θ in 𝓝 (0 : ℝ), dist c b - ε < dist c (γ θ) :=
    ev_lt (continuous_const.dist hγ) (by show dist c b - ε < dist c (γ 0); rw [γ0]; linarith)
  obtain ⟨θ, f1, e1, e2, e3, e4, e5, e6⟩ :=
    (γf.and_eventually (E1.and (E2.and (E3.and (E4.and (E5.and E6)))))).exists
  have ga : dist a (γ θ) = dist a b := by rw [dist_comm, γa θ, dist_comm]
  have h' : QuadOK a (γ θ) c d :=
    ⟨h.na, by rw [γn θ]; exact h.nb, h.nc, h.nd, by rw [ga]; exact h.eab,
      ⟨e1.le, by linarith [h.ebc.2]⟩, h.ecd, h.eda, h.dac, e2.le, e3.le, e4.le, h.t3, e5.le⟩
  have hm := hmin _ _ _ _ h'
  have hT'' : triple a c (γ θ) ≠ 0 := by rw [triple_swap]; exact neg_ne_zero.2 e3.ne'
  have x1 : tau3 a b c = Flyspeck.taum ‖a‖ ‖c‖ ‖b‖ (dist c b) (dist a b) (dist a c) := by
    rw [tau3_swap, tau3_eq_taum hT']
  have x2 : tau3 a (γ θ) c =
      Flyspeck.taum ‖a‖ ‖c‖ ‖b‖ (dist c (γ θ)) (dist a b) (dist a c) := by
    rw [tau3_swap, tau3_eq_taum hT'', γn θ, ga]
  rw [tauQ_slice tm h, tauQ_slice tm h', x1, x2] at hm
  have hlt := Hε (dist c (γ θ)) e6 (by rw [dist_comm c, cb]; exact f1)
  linarith

/-- The four edges of a minimizer, when a diagonal is more than `3`. -/
theorem quad_edges (tm : Flyspeck.P_main_nonlinear_terminal_v11) {a b c d : Space}
    (h : QuadOK a b c d)
    (hmin : ∀ a' b' c' d', QuadOK a' b' c' d' → tauQ a b c d ≤ tauQ a' b' c' d')
    (hdiag : 3 < dist b d) :
    dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d a = 2 := by
  have m1 : ∀ a' b' c' d', QuadOK a' b' c' d' → tauQ c d a b ≤ tauQ a' b' c' d' := by
    intro a' b' c' d' h'
    rw [← tauQ_rot, ← tauQ_rot]
    exact hmin _ _ _ _ h'
  have m2 : ∀ a' b' c' d', QuadOK a' b' c' d' → tauQ (-c) (-b) (-a) (-d) ≤ tauQ a' b' c' d' := by
    intro a' b' c' d' h'
    rw [tauQ_refl, ← tauQ_rot]
    exact hmin _ _ _ _ h'
  have m3 : ∀ a' b' c' d', QuadOK a' b' c' d' → tauQ (-a) (-d) (-c) (-b) ≤ tauQ a' b' c' d' := by
    intro a' b' c' d' h'
    rw [tauQ_refl, ← tauQ_rot, ← tauQ_rot, ← tauQ_rot]
    exact hmin _ _ _ _ h'
  have k1 := quad_edge_min tm h hmin hdiag
  have k2 := quad_edge_min tm h.rot.rot m1 (by rw [dist_comm]; exact hdiag)
  have k3 := quad_edge_min tm h.rot.refl m2 (by rw [dist_neg_neg]; exact hdiag)
  have k4 := quad_edge_min tm h.rot.rot.rot.refl m3 (by rw [dist_neg_neg, dist_comm]; exact hdiag)
  rw [dist_neg_neg] at k3 k4
  exact ⟨by rw [dist_comm]; exact k3, k1, by rw [dist_comm]; exact k4, k2⟩

/-- `ARDBZYE`. -/
theorem ARDBZYE (tm : Flyspeck.P_main_nonlinear_terminal_v11) :
    scsArrow {scs_4I2} {scs_4T1, scs_4T2} := by
  refine arrow_of_mm ?_ ?_ ?_
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨isScs_4T1, isScs_4T2⟩
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _⟩
  intro vv hvv
  obtain ⟨hB, hmin0, hneg⟩ := hvv.1.1
  obtain ⟨hq, e⟩ := quadOK_of_BBs hB
  have hP := poly_of_BBs isScs_4I2 (by norm_num) hB
  have hmin : ∀ a' b' c' d', QuadOK a' b' c' d' →
      tauQ (vv 0) (vv 1) (vv 2) (vv 3) ≤ tauQ a' b' c' d' := by
    intro a' b' c' d' h'
    have h1 := hmin0 _ h'.mem_4I2
    unfold scs_4I2 at h1
    rw [taustar_poly (by norm_num) hP, taustar_poly (by norm_num) h'.poly] at h1
    have e2 : tauS 4 vv = tauQ (vv 0) (vv 1) (vv 2) (vv 3) := congrArg (tauS 4) e
    unfold tauQ at e2 ⊢
    linarith
  unfold scs_4I2 at hB hneg
  rw [taustar_mk] at hneg
  have H := BBs_dist hB
  bb_facts H
  have all2 : dist (vv 0) (vv 1) = 2 ∧ dist (vv 1) (vv 2) = 2 ∧ dist (vv 2) (vv 3) = 2 ∧
      dist (vv 3) (vv 0) = 2 →
      ∃ t ∈ ({scs_4T1, scs_4T2} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
    rintro ⟨e01, e12, e23, e30⟩
    rw [dist_comm] at e30
    refine ⟨scs_4T1, Or.inl rfl, vv, ?_, ?_⟩
    · exact BBs_bounds (by norm_num) hB (periodic2_csAdj _ _ _) (periodic2_csAdj _ _ _)
        (by bb_goal vv [])
    · unfold scs_4T1
      rw [taustar_mk]
      exact hneg
  by_cases h13 : 3 < dist (vv 1) (vv 3)
  · exact all2 (quad_edges tm hq hmin h13)
  by_cases h02 : 3 < dist (vv 0) (vv 2)
  · have m1 : ∀ a' b' c' d', QuadOK a' b' c' d' →
        tauQ (vv 3) (vv 0) (vv 1) (vv 2) ≤ tauQ a' b' c' d' := by
      intro a' b' c' d' h'
      rw [← tauQ_rot, ← tauQ_rot, ← tauQ_rot]
      exact hmin _ _ _ _ h'
    obtain ⟨k1, k2, k3, k4⟩ := quad_edges tm hq.rot.rot.rot m1 h02
    exact all2 ⟨k2, k3, k4, k1⟩
  refine ⟨scs_4T2, Or.inr rfl, vv, ?_, ?_⟩
  · have u1 := not_lt.1 h13
    have u2 := not_lt.1 h02
    exact BBs_bounds (by norm_num) hB (periodic2_csAdj _ _ _) (periodic2_csAdj _ _ _)
      (by bb_goal vv [])
  · unfold scs_4T2
    rw [taustar_mk]
    exact hneg

end Kepler.Sample
