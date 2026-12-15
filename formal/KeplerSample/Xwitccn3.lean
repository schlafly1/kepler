/-
Sample port: the triangle case of `XWITCCN` (`local/XWITCCN.hl`, `XWITCCN_CASE_3`).

`XWITCCN_3`: if a configuration of the initial triangle `scs_3I1` has `taustar < 0`, then
`taustar` has a negative minimum on the configurations (`BBprime ≠ ∅`).

The configurations are the periodic sequences of the triples of the compact set `triK` (norms
and distances between `2` and `2 h0`), and `taustar` is `tau3` of the triple, which is continuous
on `triK`: two points of a triple are not collinear with the origin, so the dihedral angles are
continuous there.

`no_contravening_x`: the chain of `Wmlnymd.lean` with the main estimate replaced by its four
hypotheses.
-/
import KeplerSample.Eapgle
import KeplerSample.Wmlnymd

namespace Kepler.Sample
open Set Function Real

/-! ### Continuity of the dihedral angle -/

/-- The projection that `dihV` uses does not vanish for two points of a triple. -/
theorem proj_ne {a c : Space} (ha : 2 ≤ ‖a‖) (ha' : ‖a‖ ≤ 2 * h0) (hc : 2 ≤ ‖c‖)
    (hc' : ‖c‖ ≤ 2 * h0) (hd : 2 ≤ dist a c) (hd' : dist a c ≤ 2 * h0) :
    projA c a ≠ 0 := by
  unfold projA
  intro h
  have key := congrArg (fun v => inner ℝ a v) h
  simp only [inner_sub_right, inner_smul_right, inner_zero_right] at key
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at key
  have hdist : dist a c ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a c + ‖c‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
  unfold h0 at ha' hc' hd'
  obtain ⟨x, hx⟩ : ∃ x, x = ‖a‖ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ‖c‖ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = inner ℝ a c := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = dist a c := ⟨_, rfl⟩
  rw [← hx, ← hy, ← hp] at key hdist
  rw [← hdd] at hdist hd hd'
  rw [← hx] at ha ha'
  rw [← hy] at hc hc'
  have hfac : (p - x * y) * (p + x * y) = 0 := by nlinarith
  rcases mul_eq_zero.1 hfac with e | e
  · have e' : p = x * y := by linarith
    have : d ^ 2 = (x - y) ^ 2 := by rw [hdist, e']; ring
    nlinarith
  · have e' : p = -(x * y) := by linarith
    have : d ^ 2 = (x + y) ^ 2 := by rw [hdist, e']; ring
    nlinarith

theorem dihV_continuousAt {q : Space × Space × Space} (n2 : projA q.1 q.2.1 ≠ 0)
    (n3 : projA q.1 q.2.2 ≠ 0) :
    ContinuousAt (fun q : Space × Space × Space => dihV 0 q.1 q.2.1 q.2.2) q := by
  have hA : Continuous fun q : Space × Space × Space => projA q.1 q.2.1 := by
    unfold projA
    fun_prop
  have hB : Continuous fun q : Space × Space × Space => projA q.1 q.2.2 := by
    unfold projA
    fun_prop
  simp only [dihV_proj]
  refine Real.continuous_arccos.continuousAt.comp (ContinuousAt.div ?_ ?_ ?_)
  · exact (hA.inner hB).continuousAt
  · exact (hA.norm.mul hB.norm).continuousAt
  · exact mul_ne_zero (norm_ne_zero_iff.2 n2) (norm_ne_zero_iff.2 n3)

theorem continuous_rho : Continuous Flyspeck.rho := by
  unfold Flyspeck.rho Flyspeck.ly Flyspeck.interp
  fun_prop

/-! ### The triples -/

/-- The triples of points with norms and distances between `2` and `2 h0`. -/
def triK : Set (Space × Space × Space) :=
  {p | (2 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 2 * h0) ∧ (2 ≤ ‖p.2.1‖ ∧ ‖p.2.1‖ ≤ 2 * h0) ∧
    (2 ≤ ‖p.2.2‖ ∧ ‖p.2.2‖ ≤ 2 * h0) ∧ (2 ≤ dist p.1 p.2.1 ∧ dist p.1 p.2.1 ≤ 2 * h0) ∧
    (2 ≤ dist p.1 p.2.2 ∧ dist p.1 p.2.2 ≤ 2 * h0) ∧
    (2 ≤ dist p.2.1 p.2.2 ∧ dist p.2.1 p.2.2 ≤ 2 * h0)}

theorem isClosed_pre {f : Space × Space × Space → ℝ} (hf : Continuous f) :
    IsClosed {p | 2 ≤ f p ∧ f p ≤ 2 * h0} :=
  isClosed_Icc.preimage hf

theorem triK_compact : IsCompact triK := by
  have c1 := isClosed_pre (f := fun p => ‖p.1‖) (by fun_prop)
  have c2 := isClosed_pre (f := fun p => ‖p.2.1‖) (by fun_prop)
  have c3 := isClosed_pre (f := fun p => ‖p.2.2‖) (by fun_prop)
  have c4 := isClosed_pre (f := fun p => dist p.1 p.2.1) (by fun_prop)
  have c5 := isClosed_pre (f := fun p => dist p.1 p.2.2) (by fun_prop)
  have c6 := isClosed_pre (f := fun p => dist p.2.1 p.2.2) (by fun_prop)
  have hcl : IsClosed triK := c1.inter (c2.inter (c3.inter (c4.inter (c5.inter c6))))
  have hK : IsCompact (Metric.closedBall (0 : Space) (2 * h0) ×ˢ
      (Metric.closedBall (0 : Space) (2 * h0) ×ˢ Metric.closedBall (0 : Space) (2 * h0))) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine hK.of_isClosed_subset hcl ?_
  rintro ⟨a, b, c⟩ ⟨⟨-, ha⟩, ⟨-, hb⟩, ⟨-, hc⟩, -⟩
  exact ⟨mem_closedBall_zero_iff.2 ha, mem_closedBall_zero_iff.2 hb,
    mem_closedBall_zero_iff.2 hc⟩

theorem tau3_continuousOn :
    ContinuousOn (fun p : Space × Space × Space => tau3 p.1 p.2.1 p.2.2) triK := by
  rintro ⟨a, b, c⟩ ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
  apply ContinuousAt.continuousWithinAt
  have d1' : 2 ≤ dist b a := by rwa [dist_comm]
  have d2' : dist b a ≤ 2 * h0 := by rwa [dist_comm]
  have e1' : 2 ≤ dist c a := by rwa [dist_comm]
  have e2' : dist c a ≤ 2 * h0 := by rwa [dist_comm]
  have f1' : 2 ≤ dist c b := by rwa [dist_comm]
  have f2' : dist c b ≤ 2 * h0 := by rwa [dist_comm]
  have hr := continuous_rho
  have s2 : Continuous fun p : Space × Space × Space => (p.2.1, p.2.2, p.1) :=
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
  have s3 : Continuous fun p : Space × Space × Space => (p.2.2, p.1, p.2.1) :=
    (continuous_snd.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have D1 : ContinuousAt (fun p : Space × Space × Space => dihV 0 p.1 p.2.1 p.2.2) (a, b, c) :=
    dihV_continuousAt (q := (a, b, c)) (proj_ne b1 b2 a1 a2 d1' d2') (proj_ne c1 c2 a1 a2 e1' e2')
  have D2 : ContinuousAt (fun p : Space × Space × Space => dihV 0 p.2.1 p.2.2 p.1) (a, b, c) :=
    ContinuousAt.comp (g := fun q : Space × Space × Space => dihV 0 q.1 q.2.1 q.2.2)
      (f := fun p : Space × Space × Space => (p.2.1, p.2.2, p.1)) (x := (a, b, c))
      (dihV_continuousAt (q := (b, c, a)) (proj_ne c1 c2 b1 b2 f1' f2')
        (proj_ne a1 a2 b1 b2 d1 d2)) s2.continuousAt
  have D3 : ContinuousAt (fun p : Space × Space × Space => dihV 0 p.2.2 p.1 p.2.1) (a, b, c) :=
    ContinuousAt.comp (g := fun q : Space × Space × Space => dihV 0 q.1 q.2.1 q.2.2)
      (f := fun p : Space × Space × Space => (p.2.2, p.1, p.2.1)) (x := (a, b, c))
      (dihV_continuousAt (q := (c, a, b)) (proj_ne a1 a2 c1 c2 e1 e2)
        (proj_ne b1 b2 c1 c2 f1 f2)) s3.continuousAt
  have N1 : ContinuousAt (fun p : Space × Space × Space => Flyspeck.rho ‖p.1‖) (a, b, c) :=
    (hr.comp continuous_fst.norm).continuousAt
  have N2 : ContinuousAt (fun p : Space × Space × Space => Flyspeck.rho ‖p.2.1‖) (a, b, c) :=
    (hr.comp (continuous_fst.comp continuous_snd).norm).continuousAt
  have N3 : ContinuousAt (fun p : Space × Space × Space => Flyspeck.rho ‖p.2.2‖) (a, b, c) :=
    (hr.comp (continuous_snd.comp continuous_snd).norm).continuousAt
  unfold tau3
  exact (((N1.mul D1).add (N2.mul D2)).add (N3.mul D3)).sub continuousAt_const

/-- The periodic sequence of a triple. -/
def tri3 (p : Space × Space × Space) (i : ℕ) : Space :=
  if i % 3 = 0 then p.1 else if i % 3 = 1 then p.2.1 else p.2.2

theorem tri3_012 {p : Space × Space × Space} :
    tri3 p 0 = p.1 ∧ tri3 p 1 = p.2.1 ∧ tri3 p 2 = p.2.2 := by
  simp [tri3]

theorem taustar_3 (vv : ℕ → Space) : scs_3I1.taustar vv = tau3 (vv 0) (vv 1) (vv 2) := by
  have ed : dTame 3 = 0 := by unfold dTame; simp
  unfold Scs.taustar
  rw [show scs_3I1 = mkUnadorned 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6)
    from rfl, dsv_unadorned, ed, sub_zero]
  exact if_pos le_rfl

theorem csAdj3 (a1 a2 : ℝ) :
    csAdj 3 a1 a2 0 1 = a1 ∧ csAdj 3 a1 a2 0 2 = a1 ∧ csAdj 3 a1 a2 1 2 = a1 := by
  simp [csAdj]

/-- The sequence of a triple of `triK` is a configuration. -/
theorem tri3_mem {p : Space × Space × Space} (hp : p ∈ triK) : tri3 p ∈ scs_3I1.BBs := by
  obtain ⟨v1, v2, v3⟩ := p
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨c12, e12⟩, ⟨c13, e13⟩, ⟨c23, e23⟩⟩ := hp
  have hvv : ∀ i, tri3 (v1, v2, v3) i =
      if i % 3 = 0 then v1 else if i % 3 = 1 then v2 else v3 := fun _ => rfl
  have c21 : 2 ≤ dist v2 v1 := by rwa [dist_comm]
  have c31 : 2 ≤ dist v3 v1 := by rwa [dist_comm]
  have c32 : 2 ≤ dist v3 v2 := by rwa [dist_comm]
  have e21 : dist v2 v1 ≤ 2 * h0 := by rwa [dist_comm]
  have e31 : dist v3 v1 ≤ 2 * h0 := by rwa [dist_comm]
  have e32 : dist v3 v2 ≤ 2 * h0 := by rwa [dist_comm]
  refine ⟨?_, ?_, ?_, Or.inl le_rfl⟩
  · rintro _ ⟨i, rfl⟩
    rw [hvv]
    split_ifs
    · exact mem_annulus a1 b1
    · exact mem_annulus a2 b2
    · exact mem_annulus a3 b3
  · intro i
    show tri3 (v1, v2, v3) (i + 3) = tri3 (v1, v2, v3) i
    rw [hvv, hvv, Nat.add_mod_right]
  · intro i j
    show csAdj 3 2 (2 * h0) i j ≤ dist (tri3 (v1, v2, v3) i) (tri3 (v1, v2, v3) j) ∧
      dist (tri3 (v1, v2, v3) i) (tri3 (v1, v2, v3) j) ≤ csAdj 3 (2 * h0) 6 i j
    rw [hvv i, hvv j]
    unfold csAdj
    rw [← Nat.mod_add_mod i 3 1, ← Nat.mod_add_mod j 3 1]
    have hr : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hs : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize i % 3 = r at hr ⊢
    generalize j % 3 = s at hs ⊢
    interval_cases r <;> interval_cases s <;> simp <;>
      first
      | done
      | exact ⟨by assumption, by assumption⟩

/-- The first three points of a configuration are a triple of `triK`. -/
theorem mem_triK {vv : ℕ → Space} (h : vv ∈ scs_3I1.BBs) : (vv 0, vv 1, vv 2) ∈ triK := by
  obtain ⟨hV, -, hb, -⟩ := h
  have hb' : ∀ i j, csAdj 3 2 (2 * h0) i j ≤ dist (vv i) (vv j) ∧
      dist (vv i) (vv j) ≤ csAdj 3 (2 * h0) 6 i j := hb
  have nb : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 2 * h0 := by
    intro i
    have := annulus_bounds hV (show vv i ∈ Scs.nodes vv from ⟨i, rfl⟩)
    rw [dist_zero_right] at this
    exact ⟨this.1, by unfold h0; linarith [this.2]⟩
  obtain ⟨x1, x2, x3⟩ := csAdj3 2 (2 * h0)
  obtain ⟨y1, y2, y3⟩ := csAdj3 (2 * h0) 6
  have h01 := hb' 0 1
  have h02 := hb' 0 2
  have h12 := hb' 1 2
  rw [x1, y1] at h01
  rw [x2, y2] at h02
  rw [x3, y3] at h12
  exact ⟨nb 0, nb 1, nb 2, h01, h02, h12⟩

/-- `XWITCCN_CASE_3`: the triangle case of `XWITCCN`. -/
theorem XWITCCN_3 {vv : ℕ → Space} (hvv : vv ∈ scs_3I1.BBs) (hneg : scs_3I1.taustar vv < 0) :
    scs_3I1.BBprime ≠ ∅ := by
  obtain ⟨p, hpK, hmin⟩ :=
    triK_compact.exists_isMinOn ⟨_, mem_triK hvv⟩ tau3_continuousOn
  have hle : ∀ ww ∈ scs_3I1.BBs, scs_3I1.taustar (tri3 p) ≤ scs_3I1.taustar ww := by
    intro ww hww
    have h := isMinOn_iff.1 hmin
    have : tau3 p.1 p.2.1 p.2.2 ≤ tau3 (ww 0) (ww 1) (ww 2) :=
      h (ww 0, ww 1, ww 2) (mem_triK hww)
    rw [taustar_3, taustar_3, tri3_012.1, tri3_012.2.1, tri3_012.2.2]
    exact this
  exact nonempty_iff_ne_empty.1
    ⟨tri3 p, tri3_mem hpK, hle, lt_of_le_of_lt (hle vv hvv) hneg⟩

/-! ### The chain -/

/-- No contravening packing, with the main estimate replaced by its four hypotheses. -/
theorem no_contravening_x (ineqs : Flyspeck.P_kcblrqc_ineq_def) (lp : Flyspeck.P_lp_ineqs)
    (hX : XWITCCN_concl) (A : ScsArrows) (T : ScsTerminals) (h3 : LFLACKU_concl)
    (hclass : Tame.TameClassification) (hplane : RestrictedHypermapsArePlanegraphs)
    (hlp : LinearProgrammingResults Tame.Archive) (V : Set Space) : ¬ contravening V :=
  no_contravening'' ineqs lp (lpMainEstimate_of_xwitccn hX A T h3) hclass hplane hlp V

end Kepler.Sample
