/-
The first half of the main statement, stage 25: the wedge of two opposite circular cones
(the shape of a 2-cell; `packing/TSKAJXY3.hl`, `MCELL2_VOL`, `MCELL2_SOL`).

`dcw u v m w c` is `rcone_ge u v c ∩ rcone_ge v u c ∩ aff_ge {u, v} {m, w}`. With
`θ = dihV u v m w`, `d = dist u v` and the four points not in a plane:

* `dcw_vol`: its volume is `θ * ((1 - c²) / c² * (d / 2)³ / 3)`;
* `dcw_sector`: its part in a small ball at `u` has the volume `θ * (ε³ * (1 - c) / 3)`;
* `dcw_mid`: its part in a small ball at the midpoint of `u` and `v` has the volume
  `2 / 3 * θ * ε³`.
The proofs are not Flyspeck's.
-/
import KeplerSample.RevolveVol
import KeplerSample.Wedge2

namespace Kepler.Sample
open Set Function Real MeasureTheory Metric

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- The wedge of two opposite circular cones. -/
def dcw (u v m w : Space) (c : ℝ) : Set Space :=
  rconeGe u v c ∩ rconeGe v u c ∩ affGe {u, v} {m, w}

theorem mem_rconeGe_iff (u v x : Space) (c : ℝ) :
    x ∈ rconeGe u v c ↔ inner ℝ (x - u) (v - u) ≥ ‖x - u‖ * ‖v - u‖ * c := by
  show inner ℝ (x - u) (v - u) ≥ dist x u * dist v u * c ↔ _
  rw [dist_eq_norm, dist_eq_norm]

theorem mem_rconeGe_opp (u v x : Space) (c : ℝ) :
    x ∈ rconeGe v u c ↔ ‖v - u‖ ^ 2 - inner ℝ (x - u) (v - u) ≥
      √(‖x - u‖ ^ 2 - 2 * inner ℝ (x - u) (v - u) + ‖v - u‖ ^ 2) * ‖v - u‖ * c := by
  rw [mem_rconeGe_iff]
  have e1 : x - v = (x - u) - (v - u) := by abel
  have e2 : u - v = -(v - u) := by abel
  have e3 : ‖x - v‖ = √(‖x - u‖ ^ 2 - 2 * inner ℝ (x - u) (v - u) + ‖v - u‖ ^ 2) := by
    rw [e1, ← norm_sub_sq_real, sqrt_sq (norm_nonneg _)]
  rw [e3, e2, norm_neg, e1, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
  constructor <;> intro h <;> linarith

/-- The two cones, in the coordinate along the axis and the norm. -/
def QD (n c : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ≥ p.2 * n * c ∧ n ^ 2 - p.1 ≥ √(p.2 ^ 2 - 2 * p.1 + n ^ 2) * n * c}

/-- A cone in an open ball at its apex. -/
def QS (n c ε : ℝ) : Set (ℝ × ℝ) := {p | p.1 ≥ p.2 * n * c ∧ p.2 < ε}

theorem QD_meas (n c : ℝ) : MeasurableSet (QD n c) :=
  ((isClosed_le (f := fun p : ℝ × ℝ => p.2 * n * c) (g := fun p : ℝ × ℝ => p.1)
      (by fun_prop) (by fun_prop)).inter
    (isClosed_le (f := fun p : ℝ × ℝ => √(p.2 ^ 2 - 2 * p.1 + n ^ 2) * n * c)
      (g := fun p : ℝ × ℝ => n ^ 2 - p.1) (by fun_prop) (by fun_prop))).measurableSet

theorem QS_meas (n c ε : ℝ) : MeasurableSet (QS n c ε) :=
  (isClosed_le (f := fun p : ℝ × ℝ => p.2 * n * c) (g := fun p : ℝ × ℝ => p.1)
      (by fun_prop) (by fun_prop)).measurableSet.inter
    (isOpen_lt (f := fun p : ℝ × ℝ => p.2) (g := fun _ : ℝ × ℝ => ε)
      (by fun_prop) (by fun_prop)).measurableSet

theorem vol_BD {a : Space} (ha : a ≠ 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    volume {y : Space | (inner ℝ y a, ‖y‖) ∈ QD ‖a‖ c} =
      ENNReal.ofReal (2 * (π * ((1 - c ^ 2) / c ^ 2) / 3 * (‖a‖ / 2) ^ 3)) := by
  rw [vol_axis ha (QD_meas _ _)]
  exact vol_dcone_std (norm_pos_iff.2 ha) hc0 hc1

theorem vol_BS {a : Space} (ha : a ≠ 0) {c ε : ℝ} (hε : 0 < ε) (hc0 : 0 < c) (hc1 : c < 1) :
    volume {y : Space | (inner ℝ y a, ‖y‖) ∈ QS ‖a‖ c ε} =
      ENNReal.ofReal (2 * π / 3 * ε ^ 3 * (1 - c)) := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  rw [vol_axis ha (QS_meas _ _ _), ← vol_sector_std hε hc0 hc1]
  have hcan : ∀ z : Space, ‖a‖ * z 2 ≥ ‖z‖ * ‖a‖ * c ↔ z 2 ≥ ‖z‖ * c := by
    intro z
    constructor <;> intro h <;> nlinarith
  apply le_antisymm
  · refine measure_mono ?_
    rintro z ⟨h1, h2⟩
    exact ⟨(hcan z).1 h1, le_of_lt h2⟩
  · have hsub : {z : Space | z 2 ≥ ‖z‖ * c ∧ ‖z‖ ≤ ε} ⊆
        {z : Space | (‖a‖ * z 2, ‖z‖) ∈ QS ‖a‖ c ε} ∪ sphere (0 : Space) ε := by
      rintro z ⟨h1, h2⟩
      rcases h2.lt_or_eq with h | h
      · exact Or.inl ⟨(hcan z).2 h1, h⟩
      · exact Or.inr (by rw [mem_sphere, dist_zero_right]; exact h)
    calc volume {z : Space | z 2 ≥ ‖z‖ * c ∧ ‖z‖ ≤ ε} ≤ _ := measure_mono hsub
      _ ≤ volume {z : Space | (‖a‖ * z 2, ‖z‖) ∈ QS ‖a‖ c ε} + volume (sphere (0 : Space) ε) :=
          measure_union_le _ _
      _ = _ := by rw [Measure.addHaar_sphere volume (0 : Space) ε, add_zero]

theorem dcw_pre {u v m w : Space} {c : ℝ} (hD : 0 < triple (v - u) (m - u) (w - u)) :
    dcw u v m w c = (fun x => -u + x) ⁻¹' (wedgeT (v - u) (m - u) (w - u) ∩
      {y : Space | (inner ℝ y (v - u), ‖y‖) ∈ QD ‖v - u‖ c}) := by
  ext x
  have e : -u + x = x - u := by abel
  rw [mem_preimage, e]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨(mem_affGe_iff_wedgeT hD x).1 h3, (mem_rconeGe_iff u v x c).1 h1,
      (mem_rconeGe_opp u v x c).1 h2⟩
  · rintro ⟨h3, h1, h2⟩
    exact ⟨⟨(mem_rconeGe_iff u v x c).2 h1, (mem_rconeGe_opp u v x c).2 h2⟩,
      (mem_affGe_iff_wedgeT hD x).2 h3⟩

theorem dcw_ball_pre {u v m w : Space} {c ε : ℝ} (hc0 : 0 < c)
    (hD : 0 < triple (v - u) (m - u) (w - u)) (hε : ε ≤ dist u v * (1 - c) / (1 + c)) :
    dcw u v m w c ∩ ball u ε = (fun x => -u + x) ⁻¹' (wedgeT (v - u) (m - u) (w - u) ∩
      {y : Space | (inner ℝ y (v - u), ‖y‖) ∈ QS ‖v - u‖ c ε}) := by
  ext x
  have e : -u + x = x - u := by abel
  rw [mem_preimage, e]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, hb⟩
    rw [mem_ball, dist_eq_norm] at hb
    exact ⟨(mem_affGe_iff_wedgeT hD x).1 h3, (mem_rconeGe_iff u v x c).1 h1, hb⟩
  · rintro ⟨h3, h1, hb⟩
    have hb' : x ∈ ball u ε := by rw [mem_ball, dist_eq_norm]; exact hb
    exact ⟨⟨⟨(mem_rconeGe_iff u v x c).2 h1,
      ball_sub_rconeGe hc0.le (ball_subset_ball hε hb')⟩,
      (mem_affGe_iff_wedgeT hD x).2 h3⟩, hb'⟩

set_option maxHeartbeats 800000 in
theorem dcw_facts_pos {u v m w : Space} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hD : 0 < triple (v - u) (m - u) (w - u)) :
    (volume (dcw u v m w c)).toReal =
        dihV u v m w * ((1 - c ^ 2) / c ^ 2 * (dist u v / 2) ^ 3 / 3) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ dist u v * (1 - c) / (1 + c) →
        (volume (dcw u v m w c ∩ ball u ε)).toReal = dihV u v m w * (ε ^ 3 * (1 - c) / 3)) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ dist u v / 2 * (1 - c) / (1 + c) →
        (volume (dcw u v m w c ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε)).toReal =
          2 / 3 * dihV u v m w * ε ^ 3) := by
  have ha : v - u ≠ 0 := fun h => hD.ne' (by rw [h]; tr)
  have hpi := pi_pos
  have hdn : dist u v = ‖v - u‖ := by rw [dist_comm, dist_eq_norm]
  refine ⟨?_, ?_, ?_⟩
  · rw [dcw_pre hD, measure_preimage_add, vol_wedge_rev hD (QD_meas _ _)
      (by rw [vol_BD ha hc0 hc1]; exact ENNReal.ofReal_ne_top), vol_BD ha hc0 hc1,
      ENNReal.toReal_ofReal (by
        have : 0 ≤ (1 - c ^ 2) / c ^ 2 := div_nonneg (by nlinarith) (by positivity)
        positivity), dihV_origin u v m w, hdn, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  · intro ε hε hε'
    rw [dcw_ball_pre hc0 hD hε', measure_preimage_add, vol_wedge_rev hD (QS_meas _ _ _)
      (by rw [vol_BS ha hε hc0 hc1]; exact ENNReal.ofReal_ne_top), vol_BS ha hε hc0 hc1,
      ENNReal.toReal_ofReal (by
        have : 0 ≤ 1 - c := by linarith
        positivity), dihV_origin u v m w, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  · intro ε hε hε'
    have hmid : v + (1 / 2 : ℝ) • (u - v) = u + (1 / 2 : ℝ) • (v - u) := by module
    have hset : dcw u v m w c ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε =
        affGe {u, v} {m, w} ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε := by
      ext x
      constructor
      · rintro ⟨⟨-, h3⟩, hb⟩
        exact ⟨h3, hb⟩
      · rintro ⟨h3, hb⟩
        refine ⟨⟨⟨ball_mid_sub_rconeGe hc0.le (ball_subset_ball hε' hb), ?_⟩, h3⟩, hb⟩
        have h2 := ball_mid_sub_rconeGe (u := v) (v := u) hc0.le
        rw [hmid, dist_comm v u] at h2
        exact h2 (ball_subset_ball hε' hb)
    rw [hset]
    exact vol_wedge hD.ne' (1 / 2) hε

theorem dcw_swap (u v m w : Space) (c : ℝ) : dcw u v m w c = dcw u v w m c := by
  unfold dcw
  rw [pair_comm m w]

/-- The wedge of two opposite cones: its volume, its part at an apex and its part at the
midpoint of the axis. -/
theorem dcw_facts {u v m w : Space} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hD : triple (v - u) (m - u) (w - u) ≠ 0) :
    (volume (dcw u v m w c)).toReal =
        dihV u v m w * ((1 - c ^ 2) / c ^ 2 * (dist u v / 2) ^ 3 / 3) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ dist u v * (1 - c) / (1 + c) →
        (volume (dcw u v m w c ∩ ball u ε)).toReal = dihV u v m w * (ε ^ 3 * (1 - c) / 3)) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ dist u v / 2 * (1 - c) / (1 + c) →
        (volume (dcw u v m w c ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε)).toReal =
          2 / 3 * dihV u v m w * ε ^ 3) := by
  rcases lt_or_gt_of_ne hD with h | h
  · have h' : 0 < triple (v - u) (w - u) (m - u) := by rw [triple_swap]; linarith
    have e : dihV u v m w = dihV u v w m := by
      rw [dihV_origin, dihV_origin u v w m, dihV_swap]
    rw [dcw_swap, e]
    exact dcw_facts_pos hc0 hc1 h'
  · exact dcw_facts_pos hc0 hc1 h

end Kepler.Sample
