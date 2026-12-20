/-
The first half of the main statement, stage 23: the inequality of the 3-cells, as an inequality
of three real variables (`nonlinear/merge_ineq.hl`: `gamma3f_gamma3f_x_div_sqrtdelta`,
`cell3_from_ineq_thm`).

* `gamma3f_factor`: `gamma3f y4 y5 y6 sqrt2 lmfun` is `√Δ` times the function
  `gamma3f_x_div_sqrtdelta` of the inequalities `QZECFIC`;
* `G3_sorted`: that function is not negative where `y6 ≤ y5 ≤ y4`, from the inequalities
  `QZECFIC wt0`, `wt0 corner`, `wt0 sqrt8`, `wt1`, `wt2 A`, `CIHTIUM` and `CJFZZDW`;
* `gamma3_nonneg` (`cell3_from_ineq`): `0 ≤ gamma3f y4 y5 y6 sqrt2 lmfun` for edges in `[2, √8]`
  with `0 < Δ`. The condition `0 < Δ` says that the circumradius of the triangle is less than
  `√2` (`D3_ups`).
-/
import KeplerSample.Gamma4B

namespace Kepler.Sample
open Real

/-- `Δ` of the simplex with the edges `√2, √2, √2` at a vertex and `a, b, c` opposite. -/
noncomputable def D3 (a b c : ℝ) : ℝ := FS.delta_x 2 2 2 (a * a) (b * b) (c * c)

/-- The function of the inequalities `QZECFIC` on that simplex. -/
noncomputable def G3 (a b c : ℝ) : ℝ :=
  FS.gamma3f_x_div_sqrtdelta (Flyspeck.h0cut a) (Flyspeck.h0cut b) (Flyspeck.h0cut c) 0 0 0
    (a * a) (b * b) (c * c)

theorem D3_cyc (a b c : ℝ) : D3 a b c = D3 b c a := by unfold D3 FS.delta_x; ring

theorem D3_swp (a b c : ℝ) : D3 a b c = D3 b a c := by unfold D3 FS.delta_x; ring

theorem D3_ups (a b c : ℝ) :
    D3 a b c = 2 * FS.ups_x (a * a) (b * b) (c * c) - a * a * (b * b) * (c * c) := by
  unfold D3 FS.delta_x FS.ups_x; ring

theorem D3_lt8 {a b c : ℝ} (pb : 0 < b) (pc : 0 < c) (hD : 0 < D3 a b c) : a * a < 8 := by
  rw [D3_ups] at hD
  have h1 : FS.ups_x (a * a) (b * b) (c * c) =
      4 * ((b * b) * (c * c)) - (b * b + c * c - a * a) ^ 2 := by unfold FS.ups_x; ring
  rw [h1] at hD
  have h2 : 0 < (b * b) * (c * c) := by positivity
  by_contra h
  push_neg at h
  nlinarith [sq_nonneg (b * b + c * c - a * a), mul_le_mul_of_nonneg_right h h2.le]

theorem solE_sym (x1 x2 x3 x4 x5 x6 : ℝ) :
    FS.sol_euler_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 =
      FS.sol_euler_x_div_sqrtdelta x3 x2 x1 x6 x5 x4 := by
  have e1 : FS.euler_a x1 x2 x3 x4 x5 x6 = FS.euler_a x3 x2 x1 x6 x5 x4 := by
    unfold FS.euler_a
    rw [show x3 * x2 * x1 = x1 * x2 * x3 by ring]
    ring
  have e2 : FS.delta_x x1 x2 x3 x4 x5 x6 = FS.delta_x x3 x2 x1 x6 x5 x4 := by
    unfold FS.delta_x; ring
  unfold FS.sol_euler_x_div_sqrtdelta
  rw [e1, e2]

theorem posD_sym (x1 x2 x3 x4 x5 x6 : ℝ) :
    FS.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 =
      FS.dih_x_div_sqrtdelta_posbranch x1 x6 x5 x4 x3 x2 := by
  have e1 : FS.delta_x4 x1 x2 x3 x4 x5 x6 = FS.delta_x4 x1 x6 x5 x4 x3 x2 := by
    unfold FS.delta_x4; ring
  have e2 : FS.delta_x x1 x2 x3 x4 x5 x6 = FS.delta_x x1 x6 x5 x4 x3 x2 := by
    unfold FS.delta_x; ring
  unfold FS.dih_x_div_sqrtdelta_posbranch
  rw [e1, e2]

theorem G3_cyc (a b c : ℝ) : G3 a b c = G3 b c a := by
  unfold G3 FS.gamma3f_x_div_sqrtdelta; ring

theorem G3_swp (a b c : ℝ) : G3 a b c = G3 b a c := by
  unfold G3 FS.gamma3f_x_div_sqrtdelta
  rw [solE_sym (b * b) 2 (a * a) 2 (c * c) 2, solE_sym (c * c) 2 (b * b) 2 (a * a) 2,
    solE_sym (a * a) 2 (c * c) 2 (b * b) 2, posD_sym (a * a) 2 (c * c) 2 (b * b) 2,
    posD_sym (b * b) 2 (a * a) 2 (c * c) 2, posD_sym (c * c) 2 (b * b) 2 (a * a) 2]
  ring

theorem matan_pos {t : ℝ} (h : 0 < t) : 0 < RealFP.matan t := by
  unfold RealFP.matan
  rw [if_pos h]
  exact div_pos (arctan_pos.2 (sqrt_pos.2 h)) (sqrt_pos.2 h)

theorem posD_pos {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hΔ : 0 < FS.delta_x x1 x2 x3 x4 x5 x6) (h4 : 0 < FS.delta_x4 x1 x2 x3 x4 x5 x6) :
    0 < FS.dih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := by
  unfold FS.dih_x_div_sqrtdelta_posbranch
  exact mul_pos (div_pos (sqrt_pos.2 (by linarith)) h4)
    (matan_pos (div_pos (by positivity) (pow_pos h4 2)))

theorem sqrt2_fs : Flyspeck.sqrt2 = √2 := by
  unfold Flyspeck.sqrt2
  exact Flyspeck.Derive.hsqrt_of_nonneg (by norm_num)

theorem lt_two_sqrt2 {p : ℝ} (hp : 2 ≤ p) (p8 : p * p < 8) : p < 2 * √2 := by
  have hs : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  by_contra h
  push_neg at h
  nlinarith [mul_nonneg (sub_nonneg.2 h)
    (add_nonneg (by linarith : (0 : ℝ) ≤ p) (by positivity : (0 : ℝ) ≤ 2 * √2))]

set_option maxHeartbeats 1600000 in
/-- The solid angle at a vertex of the triangle, in the simplex of a 3-cell. -/
theorem sol3_eq {p q w : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hw : 2 ≤ w) (p8 : p * p < 8)
    (q8 : q * q < 8) (w8 : w * w < 8) (hD : 0 < FS.delta_x (q * q) 2 (p * p) 2 (w * w) 2) :
    Flyspeck.sol_y p q Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2 w =
      √(FS.delta_x (q * q) 2 (p * p) 2 (w * w) 2) *
        FS.sol_euler_x_div_sqrtdelta (q * q) 2 (p * p) 2 (w * w) 2 := by
  have hs : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have s0 : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have pl := lt_two_sqrt2 hp p8
  have ql := lt_two_sqrt2 hq q8
  have e1 : FS.delta_x (p * p) (q * q) 2 2 2 (w * w) = FS.delta_x (q * q) 2 (p * p) 2 (w * w) 2 := by
    unfold FS.delta_x; ring
  have e2 : FS.delta_x 2 (p * p) (q * q) (w * w) 2 2 = FS.delta_x (q * q) 2 (p * p) 2 (w * w) 2 := by
    unfold FS.delta_x; ring
  have d1 := Flyspeck.Derive.dih_y_eq (y1 := p) (y2 := q) (y3 := √2) (y4 := √2) (y5 := √2)
    (y6 := w) p0 (by rw [hs, e1]; exact hD)
  have d2 := Flyspeck.Derive.dih_y_eq (y1 := q) (y2 := √2) (y3 := p) (y4 := √2) (y5 := w)
    (y6 := √2) q0 (by rw [hs]; exact hD)
  have d3 := Flyspeck.Derive.dih_y_eq (y1 := √2) (y2 := p) (y3 := q) (y4 := w) (y5 := √2)
    (y6 := √2) s0 (by rw [hs, e2]; exact hD)
  have p3 : p ≤ 3 := by nlinarith
  have q3 : q ≤ 3 := by nlinarith
  have E := euler_fs (y1 := q) (y2 := √2) (y3 := p) (x4 := 2) (x5 := w * w) (x6 := 2) q0 s0 p0
    (by rw [hs]; exact hD)
    (by
      rw [hs]
      have k1 : 0 < q * √2 * p := by positivity
      have k2 : 0 ≤ √2 * (q * q + p * p - w * w) / 2 :=
        div_nonneg (mul_nonneg s0.le (by nlinarith)) (by norm_num)
      have k3 : q * (2 + p * p - 2) / 2 = q * p * p / 2 := by ring
      have k4 : p * (q * q + 2 - 2) / 2 = p * q * q / 2 := by ring
      have k5 : 0 ≤ q * p * p / 2 := by positivity
      have k6 : 0 ≤ p * q * q / 2 := by positivity
      linarith)
    (by nlinarith [mul_pos p0 (sub_pos.2 pl)])
    (tri_lt ⟨hq, q3⟩ ⟨hp, p3⟩ hw)
    (by nlinarith [mul_pos q0 (sub_pos.2 ql)])
  rw [hs] at E
  unfold Flyspeck.sol_y
  rw [sqrt2_fs, d1, d2, d3, hs]
  linarith [E]

/-- The dihedral angle along an edge of the triangle, in the simplex of a 3-cell. -/
theorem dih3_eq {p q w : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hw : 2 ≤ w) (p8 : p * p < 8)
    (hD : 0 < FS.delta_x (p * p) 2 (w * w) 2 (q * q) 2) :
    Flyspeck.dih_y p q Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2 w =
      √(FS.delta_x (p * p) 2 (w * w) 2 (q * q) 2) *
        FS.dih_x_div_sqrtdelta_posbranch (p * p) 2 (w * w) 2 (q * q) 2 := by
  have hs : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have p0 : 0 < p := by linarith
  have e1 : FS.delta_x (p * p) (q * q) 2 2 2 (w * w) = FS.delta_x (p * p) 2 (w * w) 2 (q * q) 2 := by
    unfold FS.delta_x; ring
  have e4 : FS.delta_x4 (p * p) (q * q) 2 2 2 (w * w) =
      FS.delta_x4 (p * p) 2 (w * w) 2 (q * q) 2 := by
    unfold FS.delta_x4; ring
  have k : FS.delta_x4 (p * p) 2 (w * w) 2 (q * q) 2 = (p * p) * (q * q + w * w - p * p) := by
    unfold FS.delta_x4; ring
  rw [sqrt2_fs, Flyspeck.Derive.dih_y_eq (y1 := p) (y2 := q) (y3 := √2) (y4 := √2) (y5 := √2)
    (y6 := w) p0 (by rw [hs, e1]; exact hD), hs, Flyspeck.Derive.dih_x_congr e4 e1]
  exact dih_pos_fs (by positivity) hD (by rw [k]; exact mul_pos (by positivity) (by nlinarith))

theorem lm_cut {a : ℝ} (ha : 0 ≤ a) :
    Flyspeck.lmfun (a / 2) = FS.lfun (√(a * a) * (1 / 2)) * Flyspeck.h0cut a := by
  unfold Flyspeck.lmfun Flyspeck.h0cut FS.lfun Flyspeck.h0
  rw [sqrt_mul_self ha]
  by_cases h : a ≤ 2 * (63 / 50)
  · rw [if_pos h, if_pos (by linarith)]; ring
  · rw [if_neg h, if_neg (by intro h'; apply h; linarith)]; ring

theorem box48 {a : ℝ} (ha : 2 ≤ a ∧ a ≤ Flyspeck.sqrt8) : 4 ≤ a * a ∧ a * a ≤ 8 := by
  have h8 := Flyspeck.Derive.sqrt8_mul_self
  have h0 := Flyspeck.Derive.sqrt8_nonneg
  constructor
  · nlinarith [ha.1]
  · nlinarith [mul_self_le_mul_self (by linarith [ha.1] : (0 : ℝ) ≤ a) ha.2]

set_option maxHeartbeats 1600000 in
/-- `gamma3f_gamma3f_x_div_sqrtdelta`. -/
theorem gamma3f_factor {a b c : ℝ} (ha : 2 ≤ a ∧ a ≤ Flyspeck.sqrt8)
    (hb : 2 ≤ b ∧ b ≤ Flyspeck.sqrt8) (hc : 2 ≤ c ∧ c ≤ Flyspeck.sqrt8) (hD : 0 < D3 a b c) :
    Flyspeck.gamma3f a b c Flyspeck.sqrt2 Flyspeck.lmfun = √(D3 a b c) * G3 a b c := by
  have hs : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have a0 : 0 < a := by linarith [ha.1]
  have b0 : 0 < b := by linarith [hb.1]
  have c0 : 0 < c := by linarith [hc.1]
  have a8 : a * a < 8 := D3_lt8 b0 c0 hD
  have b8 : b * b < 8 := D3_lt8 c0 a0 (by rw [← D3_cyc]; exact hD)
  have c8 : c * c < 8 := D3_lt8 a0 b0 (by rw [← D3_cyc, ← D3_cyc]; exact hD)
  have E1 : FS.delta_x (b * b) 2 (a * a) 2 (c * c) 2 = D3 a b c := by
    unfold D3 FS.delta_x; ring
  have E2 : FS.delta_x (c * c) 2 (b * b) 2 (a * a) 2 = D3 a b c := by
    unfold D3 FS.delta_x; ring
  have E3 : FS.delta_x (a * a) 2 (c * c) 2 (b * b) 2 = D3 a b c := by
    unfold D3 FS.delta_x; ring
  have S1 := sol3_eq ha.1 hb.1 hc.1 a8 b8 c8 (by rw [E1]; exact hD)
  have S2 := sol3_eq hb.1 hc.1 ha.1 b8 c8 a8 (by rw [E2]; exact hD)
  have S3 := sol3_eq hc.1 ha.1 hb.1 c8 a8 b8 (by rw [E3]; exact hD)
  have T1 := dih3_eq ha.1 hb.1 hc.1 a8 (by rw [E3]; exact hD)
  have T2 := dih3_eq hb.1 hc.1 ha.1 b8 (by rw [E1]; exact hD)
  have T3 := dih3_eq hc.1 ha.1 hb.1 c8 (by rw [E2]; exact hD)
  rw [E1] at S1 T2
  rw [E2] at S2 T3
  rw [E3] at S3 T1
  have hv : Flyspeck.vol_y Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2 a b c =
      √(D3 a b c) / 12 := by
    rw [sqrt2_fs, Flyspeck.Derive.vol_y_eq (y1 := √2) (y2 := √2) (y3 := √2) (y4 := a) (y5 := b)
      (y6 := c) (by rw [hs]; exact hD), hs]
    rfl
  unfold Flyspeck.gamma3f Flyspeck.vol3r Flyspeck.vol3f
  rw [hv, S1, S2, S3, T1, T2, T3, lm_cut a0.le, lm_cut b0.le, lm_cut c0.le,
    Flyspeck.Derive.mm1_eq, Flyspeck.Derive.mm2_eq]
  unfold G3 FS.gamma3f_x_div_sqrtdelta
  ring

theorem dih4_222 {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 8) (hb : 4 ≤ b ∧ b ≤ 8) (hc : 4 ≤ c ∧ c ≤ 8) :
    Flyspeck.dih4_x_div_sqrtdelta_posbranch (Flyspeck.sqrt2 * Flyspeck.sqrt2)
        (Flyspeck.sqrt2 * Flyspeck.sqrt2) (Flyspeck.sqrt2 * Flyspeck.sqrt2) a b c =
      FS.dih_x_div_sqrtdelta_posbranch a 2 c 2 b 2 := by
  unfold Flyspeck.dih4_x_div_sqrtdelta_posbranch Flyspeck.rotate4
  rw [sqrt2_fs, mul_self_sqrt (by norm_num)]
  exact Flyspeck.Derive.dih_div_222 ha hc hb

section ineq
variable (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
include H

set_option maxHeartbeats 1600000 in
/-- `cell3_from_ineq_thm`, after the reduction to `y6 ≤ y5 ≤ y4`. -/
theorem G3_sorted {a b c : ℝ} (ha : 2 ≤ a ∧ a ≤ Flyspeck.sqrt8)
    (hb : 2 ≤ b ∧ b ≤ Flyspeck.sqrt8) (hc : 2 ≤ c ∧ c ≤ Flyspeck.sqrt8) (hD : 0 < D3 a b c)
    (hba : b ≤ a) (hcb : c ≤ b) : 0 ≤ G3 a b c := by
  have hlo := Flyspeck.Derive.hminus_lo
  have hhi := Flyspeck.Derive.hminus_hi
  have hpl : Flyspeck.hplus = 6627 / 5000 := by unfold Flyspeck.hplus; rfl
  have ba := box48 ha
  have bb := box48 hb
  have bc := box48 hc
  have a0 : 0 < a := by linarith [ha.1]
  have b0 : 0 < b := by linarith [hb.1]
  have c0 : 0 < c := by linarith [hc.1]
  have a8 : a * a < 8 := D3_lt8 b0 c0 hD
  have one : (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨le_rfl, le_rfl⟩
  have two : Flyspeck.sqrt2 ≤ Flyspeck.sqrt2 ∧ Flyspeck.sqrt2 ≤ Flyspeck.sqrt2 :=
    ⟨le_rfl, le_rfl⟩
  have noeta : ¬ (Flyspeck.eta_y a b c ^ 2 > 2) := by
    have hD' := hD
    rw [D3_ups] at hD'
    have hprod : 0 < a * a * (b * b) * (c * c) := by positivity
    have hu : 0 < FS.ups_x (a * a) (b * b) (c * c) := by linarith
    rw [Flyspeck.Derive.eta_y_sq hu.le, gt_iff_lt, not_lt, div_le_iff₀ hu]
    linarith
  have E3 : FS.delta_x (a * a) 2 (c * c) 2 (b * b) 2 = D3 a b c := by
    unfold D3 FS.delta_x; ring
  have k : FS.delta_x4 (a * a) 2 (c * c) 2 (b * b) 2 = (a * a) * (b * b + c * c - a * a) := by
    unfold FS.delta_x4; ring
  have hpos : 0 < FS.dih_x_div_sqrtdelta_posbranch (a * a) 2 (c * c) 2 (b * b) 2 :=
    posD_pos (by positivity) (by rw [E3]; exact hD)
      (by rw [k]; exact mul_pos (by positivity) (by linarith [bb.1, bc.1]))
  have cut : ∀ {y : ℝ}, y ≤ 2 * Flyspeck.hminus → Flyspeck.h0cut y = 1 := fun h =>
    Flyspeck.Derive.h0cut_low (by linarith)
  have cut0 : ∀ {y : ℝ}, 2 * Flyspeck.hplus < y → Flyspeck.h0cut y = 0 := fun {y} h => by
    unfold Flyspeck.h0cut Flyspeck.h0
    rw [if_neg (by rw [hpl] at h; intro h'; linarith)]
  unfold G3
  rcases le_or_gt a (2 * Flyspeck.hminus) with h1 | h1
  · rw [cut h1, cut (hba.trans h1), cut (hcb.trans (hba.trans h1))]
    rcases le_or_gt a (201 / 100) with h2 | h2
    · have h := H.QZECFIC_wt0_corner 1 1 1 a b c
      simp only [Flyspeck.ineq, Flyspeck.y_of_x] at h
      have h := h one one one ⟨ha.1, h2⟩ ⟨hb.1, by linarith⟩ ⟨hc.1, by linarith⟩
      rw [Flyspeck.Derive.gamma3f_div_eq 1 1 1 _ _ _ 0 0 0 ba bb bc] at h
      exact h
    · have h := H.QZECFIC_wt0 1 1 1 a b c
      simp only [Flyspeck.ineq, Flyspeck.y_of_x] at h
      have h := h one one one ⟨h2.le, h1⟩ ⟨hb.1, by linarith⟩ ⟨hc.1, by linarith⟩
      rw [Flyspeck.Derive.gamma3f_div_eq 1 1 1 _ _ _ 0 0 0 ba bb bc] at h
      exact h.le
  rcases lt_or_ge (2 * Flyspeck.hminus) c with h2 | h2
  · exfalso
    have h := H.CIHTIUM 1 1 1 a b c
    simp only [Flyspeck.ineq] at h
    exact noeta (h one one one ⟨h1.le, ha.2⟩ ⟨by linarith, hb.2⟩ ⟨h2.le, hc.2⟩)
  rcases lt_or_ge (2 * Flyspeck.hplus) b with h3 | h3
  · exfalso
    have h := H.CJFZZDW 1 1 1 a b c
    simp only [Flyspeck.ineq] at h
    exact noeta (h one one one ⟨by linarith, ha.2⟩ ⟨h3.le, hb.2⟩ hc)
  rcases lt_or_ge (2 * Flyspeck.hminus) b with h4 | h4
  · rw [cut h2]
    have h := H.QZECFIC_wt2_A Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2 a b c
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at h
    rcases h two two two ⟨h1.le, ha.2⟩ ⟨h4.le, hb.2⟩ ⟨hc.1, h2⟩ with h | h
    · rw [Flyspeck.Derive.gamma3f_div_eq _ _ 1 _ _ _ 0 0 0 ba bb bc, dih4_222 ba bb bc] at h
      linarith
    · exact absurd h noeta
  rcases lt_or_ge (2 * Flyspeck.hplus) a with h5 | h5
  · rw [cut h4, cut h2, cut0 h5]
    have h := H.QZECFIC_wt0_sqrt8 1 1 1 a b c
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at h
    rcases h one one one ⟨h5.le, ha.2⟩ ⟨hb.1, h4⟩ ⟨hc.1, h2⟩ with h | h
    · rw [Flyspeck.Derive.gamma3f_div_eq 0 1 1 _ _ _ 0 0 0 ba bb bc] at h
      exact h.le
    · exact absurd h noeta
  · rw [cut h4, cut h2]
    have h := H.QZECFIC_wt1 Flyspeck.sqrt2 Flyspeck.sqrt2 Flyspeck.sqrt2 a b c
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at h
    rcases h two two two ⟨h1.le, h5⟩ ⟨hb.1, h4⟩ ⟨hc.1, h2⟩ with h | h
    · rw [Flyspeck.Derive.gamma3f_div_eq _ 1 1 _ _ _ 0 0 0 ba bb bc, dih4_222 ba bb bc] at h
      linarith
    · exact absurd h noeta

/-- The function of the inequalities `QZECFIC` is not negative. -/
theorem G3_nonneg {a b c : ℝ} (ha : 2 ≤ a ∧ a ≤ Flyspeck.sqrt8)
    (hb : 2 ≤ b ∧ b ≤ Flyspeck.sqrt8) (hc : 2 ≤ c ∧ c ≤ Flyspeck.sqrt8) (hD : 0 < D3 a b c) :
    0 ≤ G3 a b c := by
  have dbca : 0 < D3 b c a := by rw [← D3_cyc]; exact hD
  have dcab : 0 < D3 c a b := by rw [← D3_cyc]; exact dbca
  have dbac : 0 < D3 b a c := by rw [← D3_swp]; exact hD
  have dacb : 0 < D3 a c b := by rw [← D3_cyc]; exact dbac
  have dcba : 0 < D3 c b a := by rw [← D3_cyc]; exact dacb
  rcases le_total b a with h1 | h1
  · rcases le_total c b with h2 | h2
    · exact G3_sorted H ha hb hc hD h1 h2
    · rcases le_total c a with h3 | h3
      · rw [G3_swp, G3_cyc]
        exact G3_sorted H ha hc hb dacb h3 h2
      · rw [G3_cyc, G3_cyc]
        exact G3_sorted H hc ha hb dcab h3 h1
  · rcases le_total c b with h2 | h2
    · rcases le_total c a with h3 | h3
      · rw [G3_swp]
        exact G3_sorted H hb ha hc dbac h1 h3
      · rw [G3_cyc]
        exact G3_sorted H hb hc ha dbca h2 h3
    · rw [G3_swp, G3_cyc, G3_cyc]
      exact G3_sorted H hc hb ha dcba h2 h1

/-- `cell3_from_ineq`. -/
theorem gamma3_nonneg {a b c : ℝ} (ha : 2 ≤ a ∧ a ≤ Flyspeck.sqrt8)
    (hb : 2 ≤ b ∧ b ≤ Flyspeck.sqrt8) (hc : 2 ≤ c ∧ c ≤ Flyspeck.sqrt8) (hD : 0 < D3 a b c) :
    0 ≤ Flyspeck.gamma3f a b c Flyspeck.sqrt2 Flyspeck.lmfun := by
  rw [gamma3f_factor ha hb hc hD]
  exact mul_nonneg (sqrt_nonneg _) (G3_nonneg H ha hb hc hD)

end ineq

end Kepler.Sample
