/-
The first half of the main statement, stage 18: the volume of a wedge in a ball at a point of
its axis (towards `KIZHLTL4` of `packing/KIZHLTL.hl`).

* `affGe_add_line`: `aff_ge s t` is invariant under the translations along the line of two
  points of `s` that are not in `t`;
* `triple_cramer`: Cramer's rule for three vectors;
* `wedgeT e a b`: the vectors `y` with `0 ≤ triple e a y` and `0 ≤ triple e y b`;
  `mem_affGe_iff_wedgeT`: `x ∈ aff_ge {u, v} {a, b} ↔ x - u ∈ wedgeT (v - u) (a - u) (b - u)`,
  when the triple product of the three vectors is positive;
* `mu_wedgeT`: the volume of `wedgeT e a b` in the unit ball is `2 / 3 * dihV 0 e a b`
  (from `mu_wedge`);
* `vol_wedge`: the volume of `aff_ge {u, v} {a, b}` in the ball of radius `ε` at a point of
  the line of `u` and `v` is `2 / 3 * dihV u v a b * ε ^ 3`, when the four points are not in
  a plane.
The proofs are not Flyspeck's.
-/
import KeplerSample.Kizhltl2b
import KeplerSample.QuadTau

namespace Kepler.Sample
open Metric Set MeasureTheory Real

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-! ### `aff_ge` -/

theorem affGe_add_line {s t : Set Space} (hfin : (s ∪ t).Finite) {a1 a2 : Space} (h1 : a1 ∈ s)
    (h2 : a2 ∈ s) (h1t : a1 ∉ t) (h2t : a2 ∉ t) {x : Space} (hx : x ∈ affGe s t) (τ : ℝ) :
    x + τ • (a2 - a1) ∈ affGe s t := by
  classical
  obtain ⟨f, hxe, hf, hf1⟩ := hx
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hxe hf1
  have m1 : a1 ∈ hfin.toFinset := hfin.mem_toFinset.2 (Or.inl h1)
  have m2 : a2 ∈ hfin.toFinset := hfin.mem_toFinset.2 (Or.inl h2)
  refine ⟨fun z => f z + ((if z = a2 then τ else 0) - (if z = a1 then τ else 0)), ?_, ?_, ?_⟩
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [add_smul, sub_smul, ite_smul, zero_smul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hxe, Finset.sum_ite_eq' _ a2,
      Finset.sum_ite_eq' _ a1, if_pos m1, if_pos m2]
    module
  · intro z hz
    show 0 ≤ f z + ((if z = a2 then τ else 0) - (if z = a1 then τ else 0))
    have hz2 : z ≠ a2 := fun h => h2t (h ▸ hz)
    have hz1 : z ≠ a1 := fun h => h1t (h ▸ hz)
    rw [if_neg hz2, if_neg hz1, sub_zero, add_zero]
    exact hf z hz
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hf1, Finset.sum_ite_eq' _ a2, Finset.sum_ite_eq' _ a1, if_pos m1,
      if_pos m2]
    ring

/-! ### Triple products -/

theorem triple_cramer (e a b y : Space) :
    triple e a b • y = triple y a b • e + triple e y b • a + triple e a y • b := by
  have h : ∀ z : Space, inner ℝ (triple e a b • y -
      (triple y a b • e + triple e y b • a + triple e a y • b)) z = 0 := by
    intro z
    tr
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (h _))

/-- The closed wedge at the axis `e`, from the half plane of `a` to the half plane of `b`. -/
def wedgeT (e a b : Space) : Set Space := {y | 0 ≤ triple e a y ∧ 0 ≤ triple e y b}

theorem wedgeT_add {e a b y : Space} (t : ℝ) : y + t • e ∈ wedgeT e a b ↔ y ∈ wedgeT e a b := by
  have e1 : triple e a (y + t • e) = triple e a y := by tr
  have e2 : triple e (y + t • e) b = triple e y b := by tr
  show (0 ≤ triple e a (y + t • e) ∧ 0 ≤ triple e (y + t • e) b) ↔ _
  rw [e1, e2]
  rfl

theorem wedgeT_smul {e a b y : Space} {c : ℝ} (hc : 0 < c) :
    c • y ∈ wedgeT e a b ↔ y ∈ wedgeT e a b := by
  have e1 : triple e a (c • y) = c * triple e a y := by tr
  have e2 : triple e (c • y) b = c * triple e y b := by tr
  show (0 ≤ triple e a (c • y) ∧ 0 ≤ triple e (c • y) b) ↔
    (0 ≤ triple e a y ∧ 0 ≤ triple e y b)
  rw [e1, e2, mul_nonneg_iff_of_pos_left hc, mul_nonneg_iff_of_pos_left hc]

set_option maxHeartbeats 800000 in
theorem mem_affGe_iff_wedgeT {u v a b : Space} (hD : 0 < triple (v - u) (a - u) (b - u))
    (x : Space) :
    x ∈ affGe {u, v} {a, b} ↔ x - u ∈ wedgeT (v - u) (a - u) (b - u) := by
  have hfin : (({u, v} : Set Space) ∪ {a, b}).Finite := Set.toFinite _
  constructor
  · intro hx
    obtain ⟨α, β, γ, δ, hγ, hδ, hsum, hxe⟩ := mem_affGe_four hx
    have hy : x - u = β • (v - u) + γ • (a - u) + δ • (b - u) := by
      have hα : α = 1 - β - γ - δ := by linarith
      rw [hxe, hα]
      module
    have e1 : triple (v - u) (a - u) (β • (v - u) + γ • (a - u) + δ • (b - u)) =
        δ * triple (v - u) (a - u) (b - u) := by tr
    have e2 : triple (v - u) (β • (v - u) + γ • (a - u) + δ • (b - u)) (b - u) =
        γ * triple (v - u) (a - u) (b - u) := by tr
    show 0 ≤ triple (v - u) (a - u) (x - u) ∧ 0 ≤ triple (v - u) (x - u) (b - u)
    rw [hy, e1, e2]
    exact ⟨mul_nonneg hδ hD.le, mul_nonneg hγ hD.le⟩
  · rintro ⟨h1, h2⟩
    have hcr := triple_cramer (v - u) (a - u) (b - u) (x - u)
    obtain ⟨D, hDe⟩ : ∃ D, D = triple (v - u) (a - u) (b - u) := ⟨_, rfl⟩
    rw [← hDe] at hcr hD
    obtain ⟨γ, hγe⟩ : ∃ γ, γ = D⁻¹ * triple (v - u) (x - u) (b - u) := ⟨_, rfl⟩
    obtain ⟨δ, hδe⟩ : ∃ δ, δ = D⁻¹ * triple (v - u) (a - u) (x - u) := ⟨_, rfl⟩
    obtain ⟨s, hse⟩ : ∃ s, s = D⁻¹ * triple (x - u) (a - u) (b - u) := ⟨_, rfl⟩
    have hγ : 0 ≤ γ := by rw [hγe]; exact mul_nonneg (inv_pos.2 hD).le h2
    have hδ : 0 ≤ δ := by rw [hδe]; exact mul_nonneg (inv_pos.2 hD).le h1
    have hy : x - u = s • (v - u) + γ • (a - u) + δ • (b - u) := by
      have : x - u = D⁻¹ • (D • (x - u)) := (inv_smul_smul₀ hD.ne' _).symm
      rw [this, hcr, smul_add, smul_add, smul_smul, smul_smul, smul_smul, ← hse, ← hγe, ← hδe]
    have hne := triple_ne (hDe ▸ hD.ne')
    have ha0 : a - u ≠ 0 := fun h => hD.ne' (by rw [hDe, h]; tr)
    have hb0 : b - u ≠ 0 := fun h => hD.ne' (by rw [hDe, h]; tr)
    have hu : u ∉ ({a, b} : Set Space) := by
      rintro (h | h)
      · exact ha0 (by rw [h, sub_self])
      · exact hb0 (by rw [mem_singleton_iff.1 h, sub_self])
    have hv : v ∉ ({a, b} : Set Space) := by
      rintro (h | h)
      · exact hne.1 (by rw [h])
      · exact hne.2.2 (by rw [mem_singleton_iff.1 h])
    have hx' : x = u + (γ • (a - u) + δ • (b - u)) + s • (v - u) := by
      have : x = u + (x - u) := by abel
      rw [this, hy]
      abel
    rw [hx']
    refine affGe_add_line hfin (by simp) (by simp) hu hv ?_ s
    obtain ⟨T, hT⟩ : ∃ T, T = γ + δ := ⟨_, rfl⟩
    rcases (add_nonneg hγ hδ).eq_or_lt with h0 | hpos
    · have g0 : γ = 0 := by linarith
      have d0 : δ = 0 := by linarith
      rw [g0, d0, zero_smul, zero_smul, add_zero, add_zero]
      exact mem_affGe_of_mem_union (Or.inl (by simp))
    · rw [← hT] at hpos
      have hc : (γ / T) • a + (δ / T) • b ∈ affGe {u, v} {a, b} :=
        convex_affGe hfin (mem_affGe_of_mem_union (Or.inr (by simp)))
          (mem_affGe_of_mem_union (Or.inr (by simp))) (div_nonneg hγ hpos.le)
          (div_nonneg hδ hpos.le) (by rw [← add_div, ← hT]; exact div_self hpos.ne')
      have hcon := conic_affGe hfin (a := u) (by simp) hu ((γ / T) • a + (δ / T) • b - u) T
        hpos (by rw [add_sub_cancel]; exact hc)
      have e : T • ((γ / T) • a + (δ / T) • b - u) = γ • (a - u) + δ • (b - u) := by
        have e1 : T * (γ / T) = γ := by field_simp
        have e2 : T * (δ / T) = δ := by field_simp
        rw [smul_sub, smul_add, smul_smul, smul_smul, e1, e2, hT]
        module
      rw [e] at hcon
      exact hcon

/-! ### The volume -/

theorem mu_wedgeT {e a b : Space} (hD : 0 < triple e a b) :
    mu (wedgeT e a b) = 2 / 3 * dihV 0 e a b := by
  have t1 : ∀ y, triple e a y = inner ℝ (cross e a) y := fun y => by tr
  have t2 : ∀ y, triple e y b = inner ℝ (cross b e) y := fun y => by tr
  have hN1 : cross e a ≠ 0 := fun h => hD.ne' (by rw [t1, h, inner_zero_left])
  have hN2 : cross b e ≠ 0 := fun h => hD.ne' (by
    have : triple e a b = inner ℝ (cross b e) a := by tr
    rw [this, h, inner_zero_left])
  obtain ⟨hmu, -, -⟩ := mu_wedge hD
  rw [← azim_dihV hD, ← hmu]
  unfold mu
  congr 1
  refine le_antisymm ?_ (measure_mono fun y hy => ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2⟩)
  have hsub : wedgeT e a b ∩ ball 0 1 ⊆ ({y | 0 < triple e a y ∧ 0 < triple e y b} ∩ ball 0 1) ∪
      ({y : Space | inner ℝ (cross e a) y = 0} ∪ {y : Space | inner ℝ (cross b e) y = 0}) := by
    rintro y ⟨⟨h1, h2⟩, hy⟩
    rcases h1.eq_or_lt with h | h
    · right; left
      show inner ℝ (cross e a) y = 0
      rw [← t1]; exact h.symm
    rcases h2.eq_or_lt with h' | h'
    · right; right
      show inner ℝ (cross b e) y = 0
      rw [← t2]; exact h'.symm
    · left
      exact ⟨⟨h, h'⟩, hy⟩
  calc volume (wedgeT e a b ∩ ball 0 1) ≤ _ := measure_mono hsub
    _ ≤ volume ({y | 0 < triple e a y ∧ 0 < triple e y b} ∩ ball 0 1) +
        volume ({y : Space | inner ℝ (cross e a) y = 0} ∪
          {y : Space | inner ℝ (cross b e) y = 0}) := measure_union_le _ _
    _ ≤ volume ({y | 0 < triple e a y ∧ 0 < triple e y b} ∩ ball 0 1) + (0 + 0) := by
        refine add_le_add le_rfl ((measure_union_le _ _).trans ?_)
        rw [volume_plane hN1, volume_plane hN2]
    _ = _ := by rw [add_zero, add_zero]

theorem dihV_origin (u v a b : Space) : dihV u v a b = dihV 0 (v - u) (a - u) (b - u) := by
  simp only [dihV, sub_zero]

theorem vol_wedge_pos {u v a b : Space} (hD : 0 < triple (v - u) (a - u) (b - u)) (lam : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (volume (affGe {u, v} {a, b} ∩ ball (u + lam • (v - u)) ε)).toReal =
      2 / 3 * dihV u v a b * ε ^ 3 := by
  obtain ⟨p, hp⟩ : ∃ p, p = u + lam • (v - u) := ⟨_, rfl⟩
  rw [← hp]
  have hset : affGe {u, v} {a, b} ∩ ball p ε = AffineMap.homothety p ε ''
      ((fun z => -p + z) ⁻¹' (wedgeT (v - u) (a - u) (b - u) ∩ ball 0 1)) := by
    ext x
    constructor
    · rintro ⟨hxW, hxb⟩
      refine ⟨p + ε⁻¹ • (x - p), ⟨?_, ?_⟩, ?_⟩
      · show -p + (p + ε⁻¹ • (x - p)) ∈ wedgeT (v - u) (a - u) (b - u)
        rw [neg_add_cancel_left, wedgeT_smul (inv_pos.2 hε)]
        have h := (mem_affGe_iff_wedgeT hD x).1 hxW
        have e : x - u = (x - p) + lam • (v - u) := by rw [hp]; abel
        rw [e, wedgeT_add] at h
        exact h
      · show -p + (p + ε⁻¹ • (x - p)) ∈ ball (0 : Space) 1
        rw [neg_add_cancel_left, mem_ball, dist_zero_right, norm_smul, norm_inv,
          Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε, mul_one, ← dist_eq_norm]
        exact hxb
      · rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left,
          smul_inv_smul₀ hε.ne', sub_add_cancel]
    · rintro ⟨z, ⟨hzW, hzb⟩, rfl⟩
      have hzW' : -p + z ∈ wedgeT (v - u) (a - u) (b - u) := hzW
      have hzb' : -p + z ∈ ball (0 : Space) 1 := hzb
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      have ez : -p + z = z - p := by abel
      rw [ez] at hzW' hzb'
      constructor
      · rw [mem_affGe_iff_wedgeT hD]
        have e : ε • (z - p) + p - u = ε • (z - p) + lam • (v - u) := by rw [hp]; abel
        rw [e, wedgeT_add, wedgeT_smul hε]
        exact hzW'
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hε.le]
        rw [mem_ball, dist_zero_right] at hzb'
        calc ε * ‖z - p‖ < ε * 1 := mul_lt_mul_of_pos_left hzb' hε
          _ = ε := mul_one ε
  rw [hset, Measure.addHaar_image_homothety, finrank_space, measure_preimage_add,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hε 3),
    dihV_origin, ← mu_wedgeT hD]
  unfold mu
  ring

/-- The volume of a wedge in a ball at a point of its axis. -/
theorem vol_wedge {u v a b : Space} (hD : triple (v - u) (a - u) (b - u) ≠ 0) (lam : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (volume (affGe {u, v} {a, b} ∩ ball (u + lam • (v - u)) ε)).toReal =
      2 / 3 * dihV u v a b * ε ^ 3 := by
  rcases lt_or_gt_of_ne hD with h | h
  · have h' : 0 < triple (v - u) (b - u) (a - u) := by rw [triple_swap]; linarith
    have e : dihV u v a b = dihV u v b a := by
      rw [dihV_origin, dihV_origin u v b a, dihV_swap]
    rw [pair_comm a b, e]
    exact vol_wedge_pos h' lam hε
  · exact vol_wedge_pos h lam hε

end Kepler.Sample
