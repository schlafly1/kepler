/-
Sample port, towards Flyspeck's `KCBLRQC` (`tame/ssreflect/KCBLRQC-compiled.hl`): the angle of a
dart as the function `dih_y` of six lengths, and a first use of a nonlinear inequality.

* `dihV_eq_dih_x`, `dihV_eq_dih_y`: the dihedral angle `dihV` at the origin as the function of
  the six squared lengths, and as Flyspeck's `dih_y`, where the three points and the origin are
  not coplanar;
* `azimDart_dih_y`: the angle of a dart of a face of a fully surrounded fan is `dih_y` of the
  lengths of the dart and of the node before it in the face (`azim_fan_eq_dih_y`);
* `tri_dart_std`: the angle of a dart of a face with three darts is `dih_y` of six lengths
  between `2` and `2.52`;
* `tri_dart_bound`: the angle of a dart of a face with three darts is more than `0.852`, from
  the nonlinear inequality `5735387903` (a hypothesis);
* `azimp_lo`: at a node with a triangle, the average angle of the triangles is at least `0.852`.
-/
import KeplerSample.NodeSums

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring))

/-! ### The dihedral angle as a function of six lengths -/

/-- The computation with the Gram matrix. -/
theorem dih_scalar {A B C p q s T : ℝ} (hA : 0 < A) (hT : T ≠ 0) (hU : 0 ≤ A * B - p ^ 2)
    (hW : 0 ≤ A * C - q ^ 2)
    (hG : T ^ 2 = A * B * C + 2 * p * q * s - A * s ^ 2 - B * q ^ 2 - C * p ^ 2) :
    arccos (A * (A * s - p * q) / (√(A * (A * B - p ^ 2)) * √(A * (A * C - q ^ 2)))) =
      FS.dih_x A B C (B + C - 2 * s) (A + C - 2 * q) (A + B - 2 * p) := by
  have hT2 : 0 < T ^ 2 := by positivity
  have hUW : (A * B - p ^ 2) * (A * C - q ^ 2) = (A * s - p * q) ^ 2 + A * T ^ 2 := by
    linear_combination (-A) * hG
  have hUWpos : 0 < (A * B - p ^ 2) * (A * C - q ^ 2) := by rw [hUW]; positivity
  have hS : 0 < √((A * B - p ^ 2) * (A * C - q ^ 2)) := sqrt_pos.2 hUWpos
  have hS2 : √((A * B - p ^ 2) * (A * C - q ^ 2)) ^ 2 = (A * s - p * q) ^ 2 + A * T ^ 2 := by
    rw [sq_sqrt hUWpos.le, hUW]
  have hR : 0 < √(A * T ^ 2) := sqrt_pos.2 (by positivity)
  obtain ⟨n, hn⟩ : ∃ n, n = A * s - p * q := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = √((A * B - p ^ 2) * (A * C - q ^ 2)) := ⟨_, rfl⟩
  rw [← hn] at hS2 ⊢
  rw [← hSdef] at hS hS2
  have e0 : √(A * (A * B - p ^ 2)) * √(A * (A * C - q ^ 2)) = A * S := by
    rw [← Real.sqrt_mul (mul_nonneg hA.le hU),
      show A * (A * B - p ^ 2) * (A * (A * C - q ^ 2)) =
        A ^ 2 * ((A * B - p ^ 2) * (A * C - q ^ 2)) by ring,
      Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le, hSdef]
  rw [e0, mul_div_mul_left _ _ hA.ne']
  have habs : -S < n ∧ n < S := abs_lt_of_sq_lt_sq' (by rw [hS2]; nlinarith) hS.le
  have hc : n / S ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by rw [lt_div_iff₀ hS]; linarith [habs.1], (div_lt_one hS).2 habs.2⟩
  have e1 : 1 - (n / S) ^ 2 = A * T ^ 2 / S ^ 2 := by
    field_simp
    linarith
  have e2 : √(1 - (n / S) ^ 2) = √(A * T ^ 2) / S := by
    rw [e1, Real.sqrt_div (by positivity), Real.sqrt_sq hS.le]
  have e3 : n / S / (√(A * T ^ 2) / S) = n / √(A * T ^ 2) := by
    field_simp
  have d4 : FS.delta_x4 A B C (B + C - 2 * s) (A + C - 2 * q) (A + B - 2 * p) = 4 * n := by
    unfold FS.delta_x4; rw [hn]; ring
  have dd : FS.delta_x A B C (B + C - 2 * s) (A + C - 2 * q) (A + B - 2 * p) = 4 * T ^ 2 := by
    unfold FS.delta_x; rw [hG]; ring
  have e4 : √(4 * A * (4 * T ^ 2)) = 4 * √(A * T ^ 2) := by
    rw [show 4 * A * (4 * T ^ 2) = 4 ^ 2 * (A * T ^ 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  unfold FS.dih_x
  rw [d4, dd, e4, show -(4 * n) / (4 * √(A * T ^ 2)) = -(n / √(A * T ^ 2)) by field_simp,
    arctan_neg, arccos, arcsin_eq_arctan hc, e2, e3]
  ring

theorem delta_x_triple (a b c : Space) :
    FS.delta_x (‖a‖ ^ 2) (‖b‖ ^ 2) (‖c‖ ^ 2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2) =
      4 * triple a b c ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
    norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  unfold FS.delta_x
  tr

/-- `dihV` at the origin, as a function of the six squared lengths. -/
theorem dihV_eq_dih_x {a b c : Space} (hT : triple a b c ≠ 0) :
    dihV 0 a b c =
      FS.dih_x (‖a‖ ^ 2) (‖b‖ ^ 2) (‖c‖ ^ 2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2) := by
  have e4 : dist b c ^ 2 = inner ℝ b b + inner ℝ c c - 2 * inner ℝ b c := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have e5 : dist a c ^ 2 = inner ℝ a a + inner ℝ c c - 2 * inner ℝ a c := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have e6 : dist a b ^ 2 = inner ℝ a a + inner ℝ b b - 2 * inner ℝ a b := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [e4, e5, e6, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  have ha : a ≠ 0 := by
    rintro rfl
    exact hT (by tr)
  have hA : 0 < inner ℝ a a := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 ha) 2
  have hG : triple a b c ^ 2 = inner ℝ a a * inner ℝ b b * inner ℝ c c +
      2 * inner ℝ a b * inner ℝ a c * inner ℝ b c - inner ℝ a a * inner ℝ b c ^ 2 -
      inner ℝ b b * inner ℝ a c ^ 2 - inner ℝ c c * inner ℝ a b ^ 2 := by tr
  have hPP : inner ℝ (projA a b) (projA a c) =
      inner ℝ a a * (inner ℝ a a * inner ℝ b c - inner ℝ a b * inner ℝ a c) := by
    unfold projA; tr
  have hPb : inner ℝ (projA a b) (projA a b) =
      inner ℝ a a * (inner ℝ a a * inner ℝ b b - inner ℝ a b ^ 2) := by
    unfold projA; tr
  have hPc : inner ℝ (projA a c) (projA a c) =
      inner ℝ a a * (inner ℝ a a * inner ℝ c c - inner ℝ a c ^ 2) := by
    unfold projA; tr
  have hU : 0 ≤ inner ℝ a a * inner ℝ b b - inner ℝ a b ^ 2 := by
    have := real_inner_self_nonneg (x := projA a b)
    rw [hPb] at this
    exact (mul_nonneg_iff_of_pos_left hA).1 this
  have hW : 0 ≤ inner ℝ a a * inner ℝ c c - inner ℝ a c ^ 2 := by
    have := real_inner_self_nonneg (x := projA a c)
    rw [hPc] at this
    exact (mul_nonneg_iff_of_pos_left hA).1 this
  rw [dihV_proj, hPP, norm_eq_sqrt_real_inner (projA a b), norm_eq_sqrt_real_inner (projA a c),
    hPb, hPc, dih_scalar hA hT hU hW hG]

/-- `dihV` at the origin, as Flyspeck's `dih_y` of the six lengths. -/
theorem dihV_eq_dih_y {a b c : Space} (hT : triple a b c ≠ 0) :
    dihV 0 a b c = Flyspeck.dih_y ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hT (by tr)
  have hd := delta_x_triple a b c
  simp only [pow_two] at hd
  rw [Flyspeck.Derive.dih_y_eq (norm_pos_iff.2 ha)
    (by rw [hd]; have := mul_self_pos.2 hT; positivity), dihV_eq_dih_x hT]
  simp only [pow_two]

/-- `azim_fan_eq_dih_y`: the angle of a dart `p` of a face, with the dart `r` before it. -/
theorem azimDart_dih_y (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {r p : Space × Space}
    (hr : r ∈ dartsOfHyp E V) (hrp : ffOfHyp 0 V E r = p) :
    azimDart V E p =
      Flyspeck.dih_y ‖p.1‖ ‖p.2‖ ‖r.1‖ (dist p.2 r.1) (dist p.1 r.1) (dist p.1 p.2) := by
  obtain ⟨c, hF, -, hT, -⟩ := face_step hfan hfs (a := r.1) (b := r.2) hr
  have hpc : p = (r.2, c) := by rw [← hrp]; exact hF
  subst hpc
  rw [dart_azim hfan hfs (a := r.1) (b := r.2) (c := c)
    (dart_edge hfan hfs (v := r.1) (u := r.2) hr).1 hF]
  have hb : ¬ Collinear ℝ {0, r.2, c} := not_collinear_of_triple hT.ne'
  have hc : ¬ Collinear ℝ {0, r.2, r.1} :=
    not_collinear_of_triple (b := r.1) (c := c) (by rw [triple_swap]; exact neg_ne_zero.2 hT.ne')
  rw [azim_eq_dihV hb hc (mu_wedge hT).2.2.le, dihV_eq_dih_y hT.ne']

/-! ### Triangles -/

/-- The angle of a dart of a face with three darts is `dih_y` of six lengths between `2` and
`2.52`. -/
theorem tri_dart_std (h : contravening V) {y : Space × Space}
    (hy : y ∈ (hypermapOfFan V (ESTD V)).dart)
    (h3 : ((hypermapOfFan V (ESTD V)).face y).ncard = 3) :
    ∃ y1 y2 y3 y4 y5 y6 : ℝ, azimDart V (ESTD V) y = Flyspeck.dih_y y1 y2 y3 y4 y5 y6 ∧
      (2 ≤ y1 ∧ y1 ≤ 63 / 25) ∧ (2 ≤ y2 ∧ y2 ≤ 63 / 25) ∧ (2 ≤ y3 ∧ y3 ≤ 63 / 25) ∧
      (2 ≤ y4 ∧ y4 ≤ 63 / 25) ∧ (2 ≤ y5 ∧ y5 ≤ 63 / 25) ∧ (2 ≤ y6 ∧ y6 ≤ 63 / 25) := by
  have hfan := CONTRAVENING_FAN h
  have hfs := CONTRAVENING_IMP_FULLY_SURROUNDED h
  obtain ⟨hd, -, -, hf⟩ := fan_elms hfan
  unfold Hypermap.face at h3
  rw [hd] at hy
  rw [hf] at h3
  have hD : FaceData V (ESTD V) y (orbitMap (ffOfHyp 0 V (ESTD V)) y)
      (nodesOf (orbitMap (ffOfHyp 0 V (ESTD V)) y))
      (edgesOf (orbitMap (ffOfHyp 0 V (ESTD V)) y)) := ⟨hfan, hfs, hy, rfl, rfl, rfl⟩
  obtain ⟨K, hcard, -, hper, -⟩ := hD.period
  obtain rfl : K = 2 := by omega
  have h1D := hD.dart (hD.ff_mem hD.mem0)
  have h2D := hD.dart (hD.ff_mem (hD.ff_mem hD.mem0))
  have hrp : ffOfHyp 0 V (ESTD V) (ffOfHyp 0 V (ESTD V) (ffOfHyp 0 V (ESTD V) y)) = y :=
    hper y hD.mem0
  obtain ⟨r, hr⟩ : ∃ r, r = ffOfHyp 0 V (ESTD V) (ffOfHyp 0 V (ESTD V) y) := ⟨_, rfl⟩
  rw [← hr] at h2D hrp
  have e1 : (ffOfHyp 0 V (ESTD V) y).1 = y.2 := ff_fst hy
  have e2 : (ffOfHyp 0 V (ESTD V) y).2 = r.1 := by rw [hr]; exact (ff_fst h1D).symm
  have e3 : r.2 = y.1 := by rw [← hrp]; exact (ff_fst h2D).symm
  obtain ⟨-, m0, m1, -⟩ := dart_edge hfan hfs (v := y.1) (u := y.2) hy
  obtain ⟨-, m2, -⟩ := dart_edge hfan hfs (v := r.1) (u := r.2) h2D
  obtain ⟨a0, b0⟩ := annulus_norm (h.2.1 m0)
  obtain ⟨a1, b1⟩ := annulus_norm (h.2.1 m1)
  obtain ⟨a2, b2⟩ := annulus_norm (h.2.1 m2)
  have hh : (2 : ℝ) * h0 = 252 / 100 := by unfold h0; norm_num
  obtain ⟨p6, q6⟩ := dart_dist h (a := y.1) (b := y.2) hy
  obtain ⟨p4, q4⟩ := dart_dist h (a := (ffOfHyp 0 V (ESTD V) y).1)
    (b := (ffOfHyp 0 V (ESTD V) y).2) h1D
  obtain ⟨p5, q5⟩ := dart_dist h (a := r.1) (b := r.2) h2D
  rw [e1, e2] at p4 q4
  rw [e3, dist_comm] at p5 q5
  rw [hh] at q4 q5 q6
  exact ⟨_, _, _, _, _, _, azimDart_dih_y hfan hfs h2D hrp, ⟨a0, by linarith⟩, ⟨a1, by linarith⟩,
    ⟨a2, by linarith⟩, ⟨p4, by linarith⟩, ⟨p5, by linarith⟩, ⟨p6, by linarith⟩⟩

/-- The angle of a dart of a face with three darts, from the inequality `5735387903`. -/
theorem tri_dart_bound (h : contravening V) (hineq : Flyspeck.r_5735387903) {y : Space × Space}
    (hy : y ∈ (hypermapOfFan V (ESTD V)).dart)
    (h3 : ((hypermapOfFan V (ESTD V)).face y).ncard = 3) :
    213 / 250 < azimDart V (ESTD V) y := by
  obtain ⟨y1, y2, y3, y4, y5, y6, e, b1, b2, b3, b4, b5, b6⟩ := tri_dart_std h hy h3
  have key := hineq y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.dart_std3, Flyspeck.ineq] at key
  rw [e]
  exact key b1 b2 b3 b4 b5 b6

/-- `azimp_lo`: at a node with a triangle, the average angle of the triangles. -/
theorem azimp_lo (h : contravening V) (hineq : Flyspeck.r_5735387903) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart)
    (hp : ((hypermapOfFan V (ESTD V)).setOfTrianglesMeetingNode d).ncard ≠ 0) :
    213 / 250 ≤ aAzim (fun n => n = 3) V d := by
  rw [(type_card h hd).1] at hp
  have hfin := Hypermap.nodeDarts_finite (hypermapOfFan V (ESTD V)) hd (fun n => n = 3)
  have hpos : (0 : ℝ) < ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d).ncard := by
    exact_mod_cast Nat.pos_of_ne_zero hp
  unfold aAzim
  rw [le_div_iff₀ hpos, finsum_mem_eq_finite_toFinset_sum _ hfin, ncard_eq_toFinset_card _ hfin]
  have := Finset.card_nsmul_le_sum hfin.toFinset (fun y => azimDart V (ESTD V) y) (213 / 250)
    (fun y hy => by
      obtain ⟨hyn, hy3⟩ := (Finite.mem_toFinset hfin).1 hy
      exact (tri_dart_bound h hineq (Hypermap.node_subset _ hd hyn) hy3).le)
  rw [nsmul_eq_mul] at this
  linarith

end Kepler.Sample
