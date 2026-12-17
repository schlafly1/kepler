/-
Sample port: two nodes of a minimizing pentagon turn together about a third (`IUNBUIG` of
`local/IUNBUIG.hl`), not as in Flyspeck.

* `rotA_add`, `rotA_smul`, `rotA_self`, `rotA_dist2`, `rotA_triple`: the rotation `rotA x` is
  linear, fixes `x`, and keeps distances and the triple products with `x`.
* `tau3_isom`: `tau3` of two congruent triangles.
* `taum_edge_decr3`: by the inequality `6843920790`, `taum` is smaller for a smaller fourth
  length, when the other two lengths are at least `3` and their `xrr` are at most `15.53`.
* `dihV_add3`, `PB.fan3`: the pentagon is three triangles on the diagonals at a node.
* `pmove2`: the edge `(a, b)` of a minimizer has its least length, when `a` and `b` are not
  straight and the other four edges are at most `2.52`: the nodes `a`, `e` turn about `d`.
-/
import KeplerSample.PentStraight

namespace Kepler.Sample
open Set Function Real Filter Topology InnerProductGeometry

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-! ### The rotation -/

theorem rotA_add (x u v : Space) (θ : ℝ) : rotA x (u + v) θ = rotA x u θ + rotA x v θ := by
  unfold rotA
  ext i
  fin_cases i <;> simp [cross_0, cross_1, cross_2, inner_coord] <;> ring

theorem rotA_smul (x u : Space) (t θ : ℝ) : rotA x (t • u) θ = t • rotA x u θ := by
  unfold rotA
  ext i
  fin_cases i <;> simp [cross_0, cross_1, cross_2, inner_coord] <;> ring

theorem rotA_self {x : Space} (hx : x ≠ 0) (θ : ℝ) : rotA x x θ = x := by
  have := rotA_dist hx x θ
  rw [dist_self] at this
  exact dist_eq_zero.1 this

theorem rotA_dist2 {x : Space} (hx : x ≠ 0) (u v : Space) (θ : ℝ) :
    dist (rotA x u θ) (rotA x v θ) = dist u v := by
  have e : rotA x u θ - rotA x v θ = rotA x (u - v) θ := by
    rw [sub_eq_add_neg u v, ← neg_one_smul ℝ v, rotA_add, rotA_smul]
    module
  rw [dist_eq_norm, e, rotA_norm hx, dist_eq_norm]

theorem rotA_triple {x : Space} (hx : x ≠ 0) (u v : Space) (θ : ℝ) :
    triple x (rotA x u θ) (rotA x v θ) = triple x u v := by
  have hn := inv_norm_sq hx
  have hcs := cos_sq_add_sin_sq θ
  unfold rotA
  simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hn ⊢
  linear_combination (sin θ ^ 2 * ((u 1 * v 2 - u 2 * v 1) * x 0 + (u 2 * v 0 - u 0 * v 2) * x 1 +
    (u 0 * v 1 - u 1 * v 0) * x 2)) * hn + ((u 1 * v 2 - u 2 * v 1) * x 0 +
    (u 2 * v 0 - u 0 * v 2) * x 1 + (u 0 * v 1 - u 1 * v 0) * x 2) * hcs

theorem coord_cont {f : ℝ → Space} (hf : Continuous f) (i : Fin 3) :
    Continuous fun θ => f θ i :=
  (EuclideanSpace.proj i).continuous.comp hf

theorem triple_cont {f g : ℝ → Space} (hf : Continuous f) (hg : Continuous g) (w : Space) :
    Continuous fun θ => triple (f θ) (g θ) w := by
  simp only [triple_coord]
  have F := coord_cont hf
  have G := coord_cont hg
  exact ((((G 1).mul continuous_const).sub ((G 2).mul continuous_const)).mul (F 0)).add
    ((((G 2).mul continuous_const).sub ((G 0).mul continuous_const)).mul (F 1)) |>.add
    ((((G 0).mul continuous_const).sub ((G 1).mul continuous_const)).mul (F 2))

/-! ### Congruent triangles -/

theorem projA_inner (x y z : Space) : inner ℝ (projA x y) (projA x z) =
    inner ℝ x x * (inner ℝ x x * inner ℝ y z - inner ℝ y x * inner ℝ z x) := by
  unfold projA
  cr

theorem dihV_isom {x y z x' y' z' : Space} (hxx : inner ℝ x' x' = inner ℝ x x)
    (hyy : inner ℝ y' y' = inner ℝ y y) (hzz : inner ℝ z' z' = inner ℝ z z)
    (hyx : inner ℝ y' x' = inner ℝ y x) (hzx : inner ℝ z' x' = inner ℝ z x)
    (hyz : inner ℝ y' z' = inner ℝ y z) : dihV 0 x' y' z' = dihV 0 x y z := by
  rw [dihV_proj, dihV_proj, norm_eq_sqrt_real_inner (projA x' y'),
    norm_eq_sqrt_real_inner (projA x' z'), norm_eq_sqrt_real_inner (projA x y),
    norm_eq_sqrt_real_inner (projA x z)]
  simp only [projA_inner]
  rw [hxx, hyy, hzz, hyx, hzx, hyz]

theorem inner_of_dist_eq {x y x' y' : Space} (nx : ‖x'‖ = ‖x‖) (ny : ‖y'‖ = ‖y‖)
    (d : dist x' y' = dist x y) : inner ℝ x' y' = inner ℝ x y := by
  have h1 := dist_sq_inner x' y'
  have h2 := dist_sq_inner x y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1 h2
  rw [nx, ny, d] at h1
  linarith

theorem tau3_isom {x y z x' y' z' : Space} (nx : ‖x'‖ = ‖x‖) (ny : ‖y'‖ = ‖y‖)
    (nz : ‖z'‖ = ‖z‖) (dxy : dist x' y' = dist x y) (dxz : dist x' z' = dist x z)
    (dyz : dist y' z' = dist y z) : tau3 x' y' z' = tau3 x y z := by
  have ixx : inner ℝ x' x' = inner ℝ x x := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, nx]
  have iyy : inner ℝ y' y' = inner ℝ y y := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ny]
  have izz : inner ℝ z' z' = inner ℝ z z := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, nz]
  have ixy := inner_of_dist_eq nx ny dxy
  have ixz := inner_of_dist_eq nx nz dxz
  have iyz := inner_of_dist_eq ny nz dyz
  have iyx : inner ℝ y' x' = inner ℝ y x :=
    (real_inner_comm x' y').trans (ixy.trans (real_inner_comm y x))
  have izx : inner ℝ z' x' = inner ℝ z x :=
    (real_inner_comm x' z').trans (ixz.trans (real_inner_comm z x))
  have izy : inner ℝ z' y' = inner ℝ z y :=
    (real_inner_comm y' z').trans (iyz.trans (real_inner_comm z y))
  unfold tau3
  rw [dihV_isom ixx iyy izz iyx izx iyz, dihV_isom iyy izz ixx izy ixy izx,
    dihV_isom izz ixx iyy ixz iyz ixy, nx, ny, nz]

/-! ### The inequality `6843920790` -/

/-- `LEMMA_6843920790`, at a point: `taum` is smaller for a smaller fourth length, when the
other two lengths are at least `3`, with `xrr` at most `15.53`. -/
theorem taum_edge_decr3 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b4 : 2 ≤ y4 ∧ y4 ≤ 301 / 100) (b5 : 3 ≤ y5) (b6 : 3 ≤ y6)
    (h5 : xrr y1 y3 y5 ≤ 1553 / 100) (h6 : xrr y1 y2 y6 ≤ 1553 / 100)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    ∃ ε > 0, ∀ y, y4 - ε < y → y < y4 →
      Flyspeck.taum y1 y2 y3 y y5 y6 < Flyspeck.taum y1 y2 y3 y4 y5 y6 := by
  have p1 : 0 < y1 := by linarith [b1.1]
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have p4 : 0 < y4 := by linarith [b4.1]
  obtain ⟨x4l, x4u⟩ := xrr_bounds2 b2 b3 b4.1
  have x5d := xrr_diag_lo b1 b3 b5
  have x6l := xrr_diag_lo b1 b2 b6
  have hlow : (2 / Flyspeck.h0 : ℝ) ^ 2 = 10000 / 3969 := by unfold Flyspeck.h0; norm_num
  rw [hlow] at x4l
  have x4u' : xrr y2 y3 y4 ≤ (301 / 100) ^ 2 := le_trans x4u (by nlinarith [b4.1, b4.2])
  have hδ : 0 < FS.delta_x 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    rw [delta_xrr y4 y5 y6 p1 p2 p3]
    exact div_pos (mul_pos (by norm_num) hd) (pow_pos (mul_pos (mul_pos p1 p2) p3) 2)
  have x6u : xrr y1 y2 y6 < 16 := by linarith
  have x5lt : xrr y1 y3 y5 < 16 := by linarith
  have x5p : 0 < xrr y1 y3 y5 := lt_of_lt_of_le (by norm_num) x5d
  have x6p : 0 < xrr y1 y2 y6 := lt_of_lt_of_le (by norm_num) x6l
  have hnum : 0 < Flyspeck.num1 (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
      (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    have key := tm.i6843920790 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) (Flyspeck.rho y1)
      (Flyspeck.rho y2) (Flyspeck.rho y3)
    simp only [Flyspeck.ineq] at key
    rw [hlow] at key
    exact key (rho_std b1) (rho_std b2) (rho_std b3) ⟨x4l, x4u'⟩ ⟨x5d, h5⟩ ⟨x6l, h6⟩
  have dX : HasDerivAt (fun y => xrr y2 y3 y) (2 * (4 / (y2 * y3)) * y4 + 0) y4 :=
    hasDerivAt_quad (4 / (y2 * y3)) 0 (8 - 4 * (y2 * y2 + y3 * y3) / (y2 * y3)) y4
      (fun x => by unfold xrr; field_simp; ring)
  have x4lt : xrr y2 y3 y4 < 16 := by norm_num at x4u'; linarith
  have hG := HasDerivAt.comp y4 (gsum_deriv (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
    (show 0 < xrr y2 y3 y4 by linarith) x4lt x5p x5lt x6p x6u hδ) dX
  have hcont : Continuous fun y : ℝ =>
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y * y) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    fun_prop
  have hev : (fun y => Flyspeck.taum y1 y2 y3 y y5 y6) =ᶠ[𝓝 y4]
      fun y => (gsum (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5)
        (xrr y1 y2 y6) ∘ fun y => xrr y2 y3 y) y - (1 + Flyspeck.const1) * π := by
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hd)] with y hy
    exact taum_gsum p1 p2 p3 hy
  have hF := (hG.sub_const ((1 + Flyspeck.const1) * π)).congr_of_eventuallyEq hev
  refine lt_of_hasDerivAt_pos hF ?_
  have hden : 0 < 2 * xrr y2 y3 y4 * (16 - xrr y2 y3 y4) *
      √(FS.delta_x 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)) :=
    mul_pos (mul_pos (mul_pos two_pos (by linarith)) (by linarith)) (Real.sqrt_pos.2 hδ)
  have hK : 0 < 2 * (4 / (y2 * y3)) * y4 + 0 := by
    have : 0 < 4 / (y2 * y3) := div_pos (by norm_num) (mul_pos p2 p3)
    nlinarith [mul_pos this p4]
  exact mul_pos (div_pos hnum hden) hK

/-! ### Three angles at a node -/

theorem dihV_add3 {x u v w : Space} (nu : ¬ Collinear ℝ {0, x, u})
    (nv : ¬ Collinear ℝ {0, x, v}) (nw : ¬ Collinear ℝ {0, x, w}) (T1 : 0 ≤ triple x u w)
    (T2 : 0 ≤ triple x u v) (T3 : 0 ≤ triple x v w)
    (hne : dihV 0 x u v ≠ π ∨ dihV 0 x v w ≠ π) :
    dihV 0 x u w = dihV 0 x u v + dihV 0 x v w := by
  have A := azim_le_pi_of_triple nu nv T2
  have B := azim_le_pi_of_triple nu nw T1
  have C := azim_le_pi_of_triple nv nw T3
  have B0 := azim_nonneg 0 x u w
  have eA := azim_eq_dihV nu nv A
  have eB := azim_eq_dihV nu nw B
  have eC := azim_eq_dihV nv nw C
  rw [← eA, ← eC] at hne
  rw [← eA, ← eB, ← eC]
  rcases azim_add nu nv nw with e | e
  · exact e.symm
  · exfalso
    have a1 : azim 0 x u v = π := by linarith
    have c1 : azim 0 x v w = π := by linarith
    rcases hne with h | h
    · exact h a1
    · exact h c1

/-- The angle at `x` is not `π`, when the triple product is not zero or the third point is on
the side of the second. -/
theorem dihV_ne_pi {x v w : Space} (x0 : x ≠ 0)
    (hc : triple x v w ≠ 0 ∨ ∃ l m : ℝ, 0 < l ∧ w = l • v + m • x) : dihV 0 x v w ≠ π := by
  intro hπ
  have s : dihV 0 x v w = angle (projA x v) (projA x w) := dihV_proj x v w
  rw [s] at hπ
  obtain ⟨hv0, r, hr, hw⟩ := angle_eq_pi_iff.1 hπ
  have key : triple x (projA x v) (projA x w) = inner ℝ x x ^ 2 * triple x v w := by
    unfold projA
    cr
  have z : triple x (projA x v) (r • projA x v) = 0 := by cr
  have T0 : triple x v w = 0 := by
    rw [hw, z] at key
    rcases mul_eq_zero.1 key.symm with h1 | h1
    · exact absurd (inner_self_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)) x0
    · exact h1
  rcases hc with h | ⟨l, m, hl, hwl⟩
  · exact h T0
  · have p : projA x w = l • projA x v := by
      rw [hwl, projA_lin, projA_self, smul_zero, add_zero]
    rw [p] at hw
    have : (l - r) • projA x v = 0 := by rw [sub_smul, hw, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · linarith
    · exact hv0 h

section
variable {l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℝ} {a b c d e : Space}

/-- The pentagon is three triangles on the diagonals at `a`. -/
theorem PB.fan3 (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) :
    tauP a b c d e = tau3 a b c + tau3 a c d + tau3 a d e := by
  have iac := h.iac
  have iad : 0 < triple a d (cross a d) := by rw [triple_cc d a]; exact h.rot.rot.rot.iac
  have iae : 0 < triple a e (cross a e) := by rw [triple_cc e a]; exact h.rot.rot.rot.rot.iab
  have ide := h.rot.rot.rot.iab
  have ida := h.rot.rot.rot.iac
  have idc : 0 < triple d c (cross d c) := by rw [triple_cc c d]; exact h.rot.rot.iab
  have a0 : a ≠ 0 := ne_zero_of_norm h.na.1
  have d0 : d ≠ 0 := ne_zero_of_norm h.nd.1
  have Sa : dihV 0 a c e = dihV 0 a c d + dihV 0 a d e := by
    refine dihV_add3 (not_collinear_of_triple iac.ne') (not_collinear_of_triple iad.ne')
      (not_collinear_of_triple iae.ne') ?_ ?_ ?_ (Or.inr (dihV_ne_pi a0 ?_))
    · rw [triple_rot a c e, triple_rot c e a]; exact h.seac
    · rw [triple_rot a c d]; exact h.scda
    · rw [triple_rot a d e]; exact h.te
    · by_cases t0 : triple a d e = 0
      · rw [triple_rot a d e] at t0
        obtain ⟨α, γ, hα, hγ, he⟩ := h.rot.rot.rot.cone t0
        exact Or.inr ⟨α, γ, hα, he⟩
      · exact Or.inl t0
  have Sd : dihV 0 d e c = dihV 0 d e a + dihV 0 d a c := by
    refine dihV_add3 (not_collinear_of_triple ide.ne') (not_collinear_of_triple ida.ne')
      (not_collinear_of_triple idc.ne') ?_ ?_ ?_ (Or.inl (dihV_ne_pi d0 ?_))
    · rw [triple_rot d e c, triple_rot e c d]; exact h.td
    · exact h.te
    · rw [triple_rot d a c, triple_rot a c d]; exact h.scda
    · by_cases t0 : triple d e a = 0
      · obtain ⟨α, γ, hα, hγ, he⟩ := h.rot.rot.rot.cone t0
        refine Or.inr ⟨γ⁻¹, -(γ⁻¹ * α), inv_pos.2 hγ, ?_⟩
        rw [he, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
        module
      · exact Or.inl t0
  rw [h.slice iac]
  unfold tauQ tau3
  rw [tauS_quad4, Sa, Sd]
  ring

/-- The diagonal `(b, d)` is not in the plane of `a`, when `a` and `b` are not straight. -/
theorem PB.sabd_pos (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) (ta : 0 < triple e a b)
    (tb : 0 < triple a b c) : 0 < triple a b d := by
  refine lt_of_le_of_ne h.sabd (fun e0 => ?_)
  obtain ⟨α, β, hd⟩ := span_of_triple h.iab e0.symm
  have k1 : triple c (α • a + β • b) a = -(β * triple a b c) := by cr
  have hs := h.scda
  rw [hd, k1] at hs
  have k2 : triple (α • a + β • b) e a = β * triple e a b := by cr
  have ht := h.te
  rw [hd, k2] at ht
  have hβ1 : β ≤ 0 := by
    by_contra hc
    have := mul_pos (not_le.1 hc) tb
    linarith
  have hβ2 : 0 ≤ β := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) ta
    linarith
  have hβ : β = 0 := le_antisymm hβ1 hβ2
  have k3 : triple (α • a + (0 : ℝ) • b) a (cross (α • a + (0 : ℝ) • b) a) = 0 := by cr
  have ida := h.rot.rot.rot.iac
  rw [hd, hβ, k3] at ida
  exact lt_irrefl _ ida

/-- `IUNBUIG`: the nodes `a`, `e` turn about `d`, and `a` moves towards `b`. -/
theorem pmove2 (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hmin : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hac : 301 / 100 < dist a c) (hbe : 301 / 100 < dist b e) (hce : 301 / 100 < dist c e)
    (H2 : h2 ≤ 63 / 25) (H3 : h3 ≤ 63 / 25) (H4 : h4 ≤ 63 / 25) (H5 : h5 ≤ 63 / 25)
    (ta : 0 < triple e a b) (tb : 0 < triple a b c) : dist a b = l1 := by
  by_contra hne
  have hab : l1 < dist a b := lt_of_le_of_ne h.eab.1 (Ne.symm hne)
  have hd0 : d ≠ 0 := ne_zero_of_norm h.nd.1
  have sabd := h.sabd_pos ta tb
  have ibc := h.rot.iab
  have ice := h.rot.rot.iac
  have icd := h.rot.rot.iab
  have ibd := h.rot.iac
  have ide := h.rot.rot.rot.iab
  have iea := h.rot.rot.rot.rot.iab
  have trA1 : ∀ r : Space, triple r b c = inner ℝ r (cross b c) := fun r => by cr
  have trA2 : ∀ r : Space, triple r b d = inner ℝ r (cross b d) := fun r => by cr
  have trA3 : ∀ r : Space, triple c d r = inner ℝ r (cross c d) := fun r => by cr
  have trE2 : ∀ r : Space, triple b c r = inner ℝ r (cross b c) := fun r => by cr
  have trE3 : ∀ r : Space, triple d r b = inner ℝ r (cross b d) := fun r => by cr
  -- the node `d`
  have kd : 0 < inner ℝ e (cross c d) ∨
      (inner ℝ e (cross c d) = 0 ∧ 0 < triple d e (cross c d)) := by
    rw [← trA3]
    rcases eq_or_lt_of_le h.td with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨l, m, hl, hm, hdc⟩ := h.rot.rot.cone e0.symm
    have key := alg_a c e l m
    rw [← hdc] at key
    rw [key]
    exact mul_pos (mul_pos hl hm) ice
  -- the triple `c d a`
  have ks : 0 < inner ℝ a (cross c d) ∨
      (inner ℝ a (cross c d) = 0 ∧ 0 < triple d a (cross c d)) := by
    rw [← trA3]
    rcases eq_or_lt_of_le h.scda with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨α, β, ha⟩ := span_of_triple icd e0.symm
    have k1 : triple (α • c + β • d) b d = -(α * triple b c d) := by cr
    have s2 := sabd
    rw [ha, k1] at s2
    have hα : α < 0 := by
      by_contra hc
      have := mul_nonneg (not_lt.1 hc) h.tc
      linarith
    have k3 : triple d (α • c + β • d) (cross c d) = -(α * triple c d (cross c d)) := by cr
    rw [ha, k3]
    have := mul_pos (neg_pos.2 hα) icd
    linarith
  -- the triple `d e b`
  have kb : 0 < inner ℝ e (cross b d) ∨
      (inner ℝ e (cross b d) = 0 ∧ 0 < triple d e (cross b d)) := by
    rw [← trE3]
    rcases eq_or_lt_of_le h.sdeb with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨α, β, he⟩ := span_of_triple ibd (by rw [triple_rot b d e]; exact e0.symm)
    have k1 : triple d (α • b + β • d) a = -(α * triple a b d) := by cr
    have ht := h.te
    rw [he, k1] at ht
    have hα : α ≤ 0 := by
      by_contra hc
      have := mul_pos (not_le.1 hc) sabd
      linarith
    have hα0 : α ≠ 0 := by
      rintro rfl
      have k2 : triple d ((0 : ℝ) • b + β • d) (cross d ((0 : ℝ) • b + β • d)) = 0 := by cr
      rw [he, k2] at ide
      exact lt_irrefl _ ide
    have k3 : triple d (α • b + β • d) (cross b d) = -(α * triple b d (cross b d)) := by cr
    rw [he, k3]
    have := mul_pos (neg_pos.2 (lt_of_le_of_ne hα hα0)) ibd
    linarith
  -- the triple `b c e`
  have kc : 0 < inner ℝ e (cross b c) ∨
      (inner ℝ e (cross b c) = 0 ∧ 0 < triple d e (cross b c)) := by
    rw [← trE2]
    rcases eq_or_lt_of_le h.sbce with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨α, β, he⟩ := span_of_triple ibc e0.symm
    have k1 : triple (α • b + β • c) a c = -(α * triple a b c) := by cr
    have hs := h.seac
    rw [he, k1] at hs
    have hα : α ≤ 0 := by
      by_contra hc
      have := mul_pos (not_le.1 hc) tb
      linarith
    have hα0 : α ≠ 0 := by
      rintro rfl
      have k2 : triple c ((0 : ℝ) • b + β • c) (cross c ((0 : ℝ) • b + β • c)) = 0 := by cr
      rw [he, k2] at ice
      exact lt_irrefl _ ice
    have hαn := lt_of_le_of_ne hα hα0
    have k4 : triple c d (α • b + β • c) = α * triple b c d := by cr
    have ht := h.td
    rw [he, k4] at ht
    have tc0 : triple b c d = 0 := by
      refine le_antisymm ?_ h.tc
      by_contra hc
      have := mul_neg_of_neg_of_pos hαn (not_le.1 hc)
      linarith
    have td0 : triple c d e = 0 := by rw [he, k4, tc0, mul_zero]
    obtain ⟨l, m, hl, hm, hc⟩ := h.rot.cone tc0
    obtain ⟨l', m', hl', hm', hd'⟩ := h.rot.rot.cone td0
    have E : d = l' • (l • b + m • d) + m' • (α • b + β • (l • b + m • d)) := by
      rw [← hc, ← he]
      exact hd'
    have comb : (l' * l + m' * (α + β * l)) • b + (l' * m + m' * β * m - 1) • d = 0 := by
      have := sub_eq_zero.2 E.symm
      rw [← this]
      module
    obtain ⟨z1, -⟩ := indep_of_triple ibd.ne' comb
    have neg : α + β * l < 0 := by
      by_contra hc
      have := mul_nonneg hm'.le (not_lt.1 hc)
      have := mul_pos hl' hl
      linarith
    have k5 : triple d (α • b + β • (l • b + m • d)) (cross b (l • b + m • d)) =
        m * (-(α + β * l)) * triple b d (cross b d) := by cr
    rw [he, hc, k5]
    exact mul_pos (mul_pos hm (by linarith)) ibd
  -- the triple `e a c`
  have kq : 0 < triple e a c ∨ ∃ l m : ℝ, 0 < l ∧ e = l • d + m • a := by
    rcases eq_or_lt_of_le h.seac with e0 | pos
    swap
    · exact Or.inl pos
    right
    obtain ⟨α, β, hcc⟩ := span_of_triple iea e0.symm
    have k1 : triple a b (α • e + β • a) = α * triple e a b := by cr
    have tb' := tb
    rw [hcc, k1] at tb'
    have hα : 0 < α := (mul_pos_iff_of_pos_right ta).1 tb'
    have k2 : triple (α • e + β • a) d a = -(α * triple d e a) := by cr
    have hs := h.scda
    rw [hcc, k2] at hs
    have te0 : triple d e a = 0 := by
      refine le_antisymm ?_ h.te
      by_contra hc
      have := mul_pos hα (not_le.1 hc)
      linarith
    obtain ⟨l, m, hl, hm, he⟩ := h.rot.rot.rot.cone te0
    exact ⟨l, m, hl, he⟩
  have hT : triple d a b ≠ 0 := by rw [triple_rot d a b]; exact sabd.ne'
  have hdx : 0 < FS.delta_x (‖d‖ * ‖d‖) (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b)
      (dist d b * dist d b) (dist d a * dist d a) := by
    have e := delta_x_triple d a b
    simp only [sq] at e
    rw [e]
    have := mul_self_pos.2 hT
    linarith
  have cdb : dist d b = dist b d := dist_comm _ _
  have cda : dist d a = dist a d := dist_comm _ _
  have x5 : xrr ‖d‖ ‖b‖ (dist d b) ≤ 1553 / 100 :=
    xrr_diag_le h.nd.1 h.nb.1 h.nc.1 (by linarith [h.ecd.2])
      (by rw [dist_comm]; linarith [h.ebc.2])
  have x6 : xrr ‖d‖ ‖a‖ (dist d a) ≤ 1553 / 100 :=
    xrr_diag_le h.nd.1 h.na.1 h.ne.1 (by rw [dist_comm]; linarith [h.ede.2])
      (by linarith [h.eea.2])
  obtain ⟨ε, hε, Hε⟩ := taum_edge_decr3 tm h.nd h.na h.nb
    ⟨by linarith [h.eab.1, h.lo.1], by linarith [h.eab.2, h.hi.1]⟩
    (by rw [cdb]; linarith [h.dbd]) (by rw [cda]; linarith [h.dad]) x5 x6 hdx
  have E1 := rotA_gt hd0 (w := b) (u := a) (by rw [triple_rot d a b]; exact sabd)
  have E2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), l1 < dist (rotA d a θ) b :=
    ((rotA_dist_tendsto d a b).eventually (lt_mem_nhds hab)).filter_mono nhdsWithin_le_nhds
  have E3 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 301 / 100 < dist (rotA d a θ) c :=
    ((rotA_dist_tendsto d a c).eventually (lt_mem_nhds hac)).filter_mono nhdsWithin_le_nhds
  have E4 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 301 / 100 < dist (rotA d e θ) b :=
    ((rotA_dist_tendsto d e b).eventually
      (lt_mem_nhds (by rw [dist_comm]; exact hbe))).filter_mono nhdsWithin_le_nhds
  have E5 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 301 / 100 < dist (rotA d e θ) c :=
    ((rotA_dist_tendsto d e c).eventually
      (lt_mem_nhds (by rw [dist_comm]; exact hce))).filter_mono nhdsWithin_le_nhds
  have E6 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < inner ℝ (rotA d a θ) (cross b c) :=
    (rotA_pos_nhds (by rw [← trA1]; exact tb)).filter_mono nhdsWithin_le_nhds
  have E7 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < inner ℝ (rotA d a θ) (cross b d) :=
    (rotA_pos_nhds (by rw [← trA2]; exact sabd)).filter_mono nhdsWithin_le_nhds
  have E8 := rotA_keep hd0 ks
  have E9 := rotA_keep hd0 kd
  have E10 := rotA_keep hd0 kc
  have E11 := rotA_keep hd0 kb
  have E12 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < triple (rotA d e θ) (rotA d a θ) b :=
    ((triple_cont (rotA_continuous d e) (rotA_continuous d a) b).continuousAt.eventually
      (lt_mem_nhds (by
        show 0 < triple (rotA d e 0) (rotA d a 0) b
        rw [rotA_zero, rotA_zero]
        exact ta))).filter_mono nhdsWithin_le_nhds
  have E13 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < triple e a c →
      0 < triple (rotA d e θ) (rotA d a θ) c := by
    by_cases pos : 0 < triple e a c
    · have := ((triple_cont (rotA_continuous d e) (rotA_continuous d a) c).continuousAt.eventually
        (lt_mem_nhds (by
          show 0 < triple (rotA d e 0) (rotA d a 0) c
          rw [rotA_zero, rotA_zero]
          exact pos))).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      filter_upwards [this] with θ hθ _
      exact hθ
    · exact Eventually.of_forall fun θ hp => absurd hp pos
  have E14 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), dist a b - ε < dist (rotA d a θ) b :=
    ((rotA_dist_tendsto d a b).eventually
      (lt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ :=
    (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and (E7.and (E8.and (E9.and (E10.and (E11.and
      (E12.and (E13.and E14))))))))))))).exists
  have f1 : dist (rotA d a θ) b < dist a b := rotA_dist_lt hd0 e1
  have na' : ‖rotA d a θ‖ = ‖a‖ := rotA_norm hd0 a θ
  have ne' : ‖rotA d e θ‖ = ‖e‖ := rotA_norm hd0 e θ
  have gda : dist (rotA d a θ) d = dist a d := rotA_dist hd0 a θ
  have gde : dist (rotA d e θ) d = dist e d := rotA_dist hd0 e θ
  have gea : dist (rotA d e θ) (rotA d a θ) = dist e a := rotA_dist2 hd0 e a θ
  have gda' : dist d (rotA d a θ) = dist d a := by rw [dist_comm, gda, dist_comm]
  have gde' : dist d (rotA d e θ) = dist d e := by rw [dist_comm, gde, dist_comm]
  have sq' : 0 ≤ triple (rotA d e θ) (rotA d a θ) c := by
    rcases kq with pos | ⟨l, m, hl, he⟩
    · exact (e13 pos).le
    · have er : rotA d e θ = l • d + m • rotA d a θ := by
        rw [he, rotA_add, rotA_smul, rotA_smul, rotA_self hd0]
      have k : ∀ r : Space, triple (l • d + m • r) r c = l * triple c d r := fun r => by cr
      rw [er, k, trA3]
      exact mul_nonneg hl.le e8.le
  have h' : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 (rotA d a θ) b c d (rotA d e θ) :=
    ⟨by rw [na']; exact h.na, h.nb, h.nc, h.nd, by rw [ne']; exact h.ne,
      ⟨e2.le, by linarith [h.eab.2]⟩, h.ebc, h.ecd, by rw [gde']; exact h.ede,
      by rw [gea]; exact h.eea, e3.le, by rw [gda]; exact h.dad, h.dbd,
      by rw [dist_comm]; exact e4.le, by rw [dist_comm]; exact e5.le,
      by rw [trA1]; exact e6.le, h.tc, by rw [trA3]; exact e9.le,
      by rw [rotA_triple hd0]; exact h.te, e12.le, by rw [trA2]; exact e7.le,
      by rw [trE2]; exact e10.le, by rw [trA3]; exact e8.le, by rw [trE3]; exact e11.le, sq',
      h.lo, h.hi, h.sh⟩
  have hm := hmin _ _ _ _ _ h'
  have R : ∀ p q : Space, tauP p b c d q = tauP d q p b c := fun p q => by
    rw [tauP_rot, tauP_rot, tauP_rot]
  have F := h.rot.rot.rot.fan3
  have F' := h'.rot.rot.rot.fan3
  have I1 : tau3 d (rotA d e θ) (rotA d a θ) = tau3 d e a := tau3_isom rfl ne' na' gde' gda' gea
  have hT' : triple d (rotA d a θ) b ≠ 0 := by
    rw [triple_rot d (rotA d a θ) b, trA2]
    exact e7.ne'
  have x1 : tau3 d a b = Flyspeck.taum ‖d‖ ‖a‖ ‖b‖ (dist a b) (dist d b) (dist d a) :=
    tau3_eq_taum hT
  have x2 : tau3 d (rotA d a θ) b =
      Flyspeck.taum ‖d‖ ‖a‖ ‖b‖ (dist (rotA d a θ) b) (dist d b) (dist d a) := by
    rw [tau3_eq_taum hT', na', gda']
  rw [R a e, R (rotA d a θ) (rotA d e θ), F, F', I1, x1, x2] at hm
  have hlt := Hε (dist (rotA d a θ) b) e14 f1
  linarith

end

end Kepler.Sample
