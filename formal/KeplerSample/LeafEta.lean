/-
The first half of the main statement, stage 37: the circumradius of a leaf (for `OXLZLEZ`;
Flyspeck `RADV_ETAY`, `EDGE_LE_2RAD`, `JSPEVYT_EXPLICIT`, `real_periodic_data` and the clause
`eta_small` of `cc_bool_model_data` in `packing/OXLZLEZ3.hl`, with other proofs).

* `leaf_eta`: `hl [u, v, w]` of a leaf is `eta_y` of the three distances, and the distances
  are at most `2 * hl [u, v, w]`.
* `leaf_eta_small`: at a critical edge, a leaf with `hl [u, v, w] < 1.34` is at a distance
  less than `2 * hminus` from `u` and from `v`.
* `LeafEnum.cc_eta_small`, `cc_per_azim`, `cc_per_gg`, `cc_per_gg3a`, `cc_per_gg3b`: clauses
  of the model for the data `LeafEnum.cc`.
-/
import KeplerSample.EdgeFinal

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- The centre of the circle through `0`, `p`, `q` in their plane. -/
theorem circum_alg (x p q : Space) (h0 : inner ℝ (cross p q) x = 0)
    (hp : 2 * inner ℝ x p = inner ℝ p p) (hq : 2 * inner ℝ x q = inner ℝ q q) :
    Flyspeck.ups_x (inner ℝ p p) (inner ℝ q q) (inner ℝ (p - q) (p - q)) * inner ℝ x x =
      inner ℝ p p * inner ℝ q q * inner ℝ (p - q) (p - q) := by
  have id : Flyspeck.ups_x (inner ℝ p p) (inner ℝ q q) (inner ℝ (p - q) (p - q)) * inner ℝ x x =
      4 * (inner ℝ (cross p q) x) ^ 2 + 4 * (inner ℝ q q * (inner ℝ x p) ^ 2 +
        inner ℝ p p * (inner ℝ x q) ^ 2 - 2 * inner ℝ p q * inner ℝ x p * inner ℝ x q) := by
    unfold Flyspeck.ups_x
    tr
  have id2 : inner ℝ (p - q) (p - q) = inner ℝ p p + inner ℝ q q - 2 * inner ℝ p q := by tr
  have ha : inner ℝ x p = inner ℝ p p / 2 := by linarith
  have hb : inner ℝ x q = inner ℝ q q / 2 := by linarith
  rw [id, h0, ha, hb, id2]
  ring

theorem eta_y_swap23 (a b c : ℝ) : Flyspeck.eta_y a b c = Flyspeck.eta_y a c b := by
  unfold Flyspeck.eta_y Flyspeck.eta_x Flyspeck.ups_x
  congr 1
  ring

set_option maxHeartbeats 800000 in
/-- The circumradius of a leaf. -/
theorem leaf_eta {V : Set Space} (hP : Packing V) {u v w : Space} (h : Leaf V [u, v, w]) :
    hl [u, v, w] = Flyspeck.eta_y (dist u v) (dist u w) (dist v w) ∧ 0 ≤ hl [u, v, w] ∧
      dist u v ≤ 2 * hl [u, v, w] ∧ dist u w ≤ 2 * hl [u, v, w] ∧
      dist v w ≤ 2 * hl [u, v, w] := by
  obtain ⟨-, -, -, huv, huw, hvw⟩ := leaf_basic hP h
  obtain ⟨c, R, hc, hR0, -⟩ := h.1.isCC h.2
  have hset : ({x | x ∈ [u, v, w]} : Set Space) = {u, v, w} := by
    ext x
    simp
  have hR : hl [u, v, w] = R := by
    unfold hl
    exact hc.radV_eq ⟨u, by simp⟩
  have hcu : dist c u = R := hc.2 u (by simp)
  have hcv : dist c v = R := hc.2 v (by simp)
  have hcw : dist c w = R := hc.2 w (by simp)
  have d1 : dist u v ≤ 2 * R := by
    have := dist_triangle u c v
    rw [dist_comm u c, hcu, hcv] at this
    linarith
  have d2 : dist u w ≤ 2 * R := by
    have := dist_triangle u c w
    rw [dist_comm u c, hcu, hcw] at this
    linarith
  have d3 : dist v w ≤ 2 * R := by
    have := dist_triangle v c w
    rw [dist_comm v c, hcv, hcw] at this
    linarith
  rw [hR]
  refine ⟨?_, hR0, d1, d2, d3⟩
  have h0 : inner ℝ (cross (v - u) (w - u)) (c - u) = 0 := by
    have hm : c - u ∈ vectorSpan ℝ ({u, v, w} : Set Space) := by
      have := hc.sub_mem (z := u) (subset_affineSpan ℝ _ (by simp))
      rwa [hset] at this
    have ho := cross_mem_orth u v w
    rw [Submodule.mem_orthogonal] at ho
    have := ho _ hm
    rw [real_inner_comm] at this
    exact this
  have e1 : inner ℝ (c - u) (c - u) = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hcu]
  have e2 : inner ℝ (c - v) (c - v) = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hcv]
  have e3 : inner ℝ (c - w) (c - w) = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hcw]
  have a2 : inner ℝ (c - v) (c - v) = inner ℝ (c - u) (c - u) -
      2 * inner ℝ (c - u) (v - u) + inner ℝ (v - u) (v - u) := by tr
  have a3 : inner ℝ (c - w) (c - w) = inner ℝ (c - u) (c - u) -
      2 * inner ℝ (c - u) (w - u) + inner ℝ (w - u) (w - u) := by tr
  have key := circum_alg (c - u) (v - u) (w - u) h0 (by linarith) (by linarith)
  have n1 : inner ℝ (v - u) (v - u) = dist u v * dist u v := by
    rw [real_inner_self_eq_norm_mul_norm, dist_comm, dist_eq_norm]
  have n2 : inner ℝ (w - u) (w - u) = dist u w * dist u w := by
    rw [real_inner_self_eq_norm_mul_norm, dist_comm, dist_eq_norm]
  have n3 : inner ℝ ((v - u) - (w - u)) ((v - u) - (w - u)) = dist v w * dist v w := by
    rw [sub_sub_sub_cancel_right, real_inner_self_eq_norm_mul_norm, dist_eq_norm]
  rw [n1, n2, n3, e1] at key
  have p1 := dist_pos.2 huv
  have p2 := dist_pos.2 huw
  have p3 := dist_pos.2 hvw
  have ppos : 0 < dist u v * dist u v * (dist u w * dist u w) * (dist v w * dist v w) := by
    positivity
  have hups : 0 < Flyspeck.ups_x (dist u v * dist u v) (dist u w * dist u w)
      (dist v w * dist v w) := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg R)
    linarith
  have hu' : 0 ≤ FS.ups_x (dist u v * dist u v) (dist u w * dist u w) (dist v w * dist v w) := by
    rw [← Flyspeck.Derive.ups_eq]
    exact hups.le
  have hsq := Flyspeck.Derive.eta_y_sq hu'
  rw [← Flyspeck.Derive.ups_eq] at hsq
  have heq : Flyspeck.eta_y (dist u v) (dist u w) (dist v w) ^ 2 = R ^ 2 := by
    rw [hsq, div_eq_iff hups.ne']
    linarith
  have hnn : 0 ≤ Flyspeck.eta_y (dist u v) (dist u w) (dist v w) := by
    unfold Flyspeck.eta_y Flyspeck.eta_x
    rw [Flyspeck.Derive.hsqrt_of_nonneg (div_nonneg ppos.le hups.le)]
    exact Real.sqrt_nonneg _
  exact (sq_eq_sq₀ hR0 hnn).1 heq.symm

/-- At a critical edge, a leaf with a small circumradius is near the two points of the edge
(`JSPEVYT_EXPLICIT`). -/
theorem leaf_eta_small (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {V : Set Space}
    (hP : Packing V) {u v w : Space} (hleaf : Leaf V [u, v, w])
    (hlo : Flyspeck.hminus ≤ hl [u, v]) (h : hl [u, v, w] < 1.34) :
    dist u w < 2 * Flyspeck.hminus ∧ dist v w < 2 * Flyspeck.hminus := by
  obtain ⟨hu, hv, hw, huv, huw, hvw⟩ := leaf_basic hP hleaf
  obtain ⟨he, h0, d1, d2, d3⟩ := leaf_eta hP hleaf
  rw [hl_pair] at hlo
  have s8 := Flyspeck.Derive.sqrt8_gt
  have b2 : 2 ≤ dist u w := hP u hu w hw huw
  have b3 : 2 ≤ dist v w := hP v hv w hw hvw
  have h' : hl [u, v, w] < 67 / 50 := by
    have : (1.34 : ℝ) = 67 / 50 := by norm_num
    linarith
  have hsq : hl [u, v, w] ^ 2 < (67 / 50 : ℝ) ^ 2 := by nlinarith
  have one : (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨le_rfl, le_rfl⟩
  constructor
  · by_contra hc
    push Not at hc
    have r := H.JSPEVYT 1 1 1 (dist u v) (dist u w) (dist v w)
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    have := r one one one ⟨by linarith, by linarith⟩ ⟨hc, by linarith⟩ ⟨b3, by linarith⟩
    rw [← he] at this
    linarith
  · by_contra hc
    push Not at hc
    have r := H.JSPEVYT 1 1 1 (dist u v) (dist v w) (dist u w)
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    have := r one one one ⟨by linarith, by linarith⟩ ⟨hc, by linarith⟩ ⟨b2, by linarith⟩
    rw [eta_y_swap23, ← he] at this
    linarith

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- The clause `eta_small` of the model. -/
theorem cc_eta_small (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hlo : Flyspeck.hminus ≤ hl [u, v]) (i : ℕ)
    (h : hl [u, v, f i] < 1.34) :
    dist u (f i) < 2 * Flyspeck.hminus ∧ dist v (f i) < 2 * Flyspeck.hminus :=
  leaf_eta_small H hP (E.leaf hP i) hlo h

theorem cc_per_azim (E : LeafEnum V u v n f) : Oxl.Periodic E.cc.azim E.cc.card := by
  intro i
  show E.hi ((i + n) % n) - az u v (f 0) (f ((i + n) % n)) =
    E.hi (i % n) - az u v (f 0) (f (i % n))
  rw [Nat.add_mod_right]

theorem cc_per_gg (E : LeafEnum V u v n f) : Oxl.Periodic E.cc.gg E.cc.card := by
  intro i
  show ∑ᶠ X ∈ E.block ((i + n) % n), cterm V u v X = ∑ᶠ X ∈ E.block (i % n), cterm V u v X
  rw [Nat.add_mod_right]

theorem cc_per_gg3a (E : LeafEnum V u v n f) : Oxl.Periodic E.cc.gg3a E.cc.card := by
  intro i
  show gammaX V (E.cellA ((i + n) % n)) lmfun * criticalWeight V (E.cellA ((i + n) % n)) =
    gammaX V (E.cellA (i % n)) lmfun * criticalWeight V (E.cellA (i % n))
  rw [Nat.add_mod_right]

theorem cc_per_gg3b (E : LeafEnum V u v n f) : Oxl.Periodic E.cc.gg3b E.cc.card := by
  intro i
  show gammaX V (E.cellB ((i + n) % n)) lmfun * criticalWeight V (E.cellB ((i + n) % n)) =
    gammaX V (E.cellB (i % n)) lmfun * criticalWeight V (E.cellB (i % n))
  rw [Nat.add_mod_right]

end LeafEnum

end Kepler.Sample
