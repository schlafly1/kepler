/-
The first half of the main statement, stage 21: the solid angles and the dihedral angles of a
tetrahedron, from the distances (for the cells `mcell4` and `mcell3` of `TSKAJXY`; Flyspeck:
`SOL_SOLID_TRIANGLE`, `SOL_SOL_Y_EXPLICIT`, `DIHX_DIH_Y_lemma` of `packing/TSKAJXY1.hl`).

* `coneT a b c`: the closed cone over a triangle; `mu_coneT`;
* `cone_ball_vol`: the volume of a cone at `u` in the ball at `u` of radius `ε`;
* `sol_of_cone`: `sol u X = 3 mu K` for a set `X` that is the cone `K` at `u`, near `u`;
* `hull_eq_cone_near`: the convex hull of four points is a cone near each of them;
* `sol_tetra`: the solid angle of a tetrahedron at a vertex is the sum of the three dihedral
  angles minus `π` (Girard's formula, `girard` of `KeplerSample/Girard.lean`);
* `dihV_dih_y`, `sol_tetra_y`: the dihedral angle and the solid angle as `dih_y` and `sol_y` of
  the six distances.
-/
import KeplerSample.TetraVol

namespace Kepler.Sample
open Metric Set MeasureTheory Real

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- The closed cone over a triangle. -/
def coneT (a b c : Space) : Set Space :=
  {y | 0 ≤ triple b c y ∧ 0 ≤ triple c a y ∧ 0 ≤ triple a b y}

theorem coneT_smul {a b c y : Space} {t : ℝ} (ht : 0 < t) :
    t • y ∈ coneT a b c ↔ y ∈ coneT a b c := by
  have e1 : triple b c (t • y) = t * triple b c y := by tr
  have e2 : triple c a (t • y) = t * triple c a y := by tr
  have e3 : triple a b (t • y) = t * triple a b y := by tr
  show (0 ≤ triple b c (t • y) ∧ 0 ≤ triple c a (t • y) ∧ 0 ≤ triple a b (t • y)) ↔
    (0 ≤ triple b c y ∧ 0 ≤ triple c a y ∧ 0 ≤ triple a b y)
  rw [e1, e2, e3, mul_nonneg_iff_of_pos_left ht, mul_nonneg_iff_of_pos_left ht,
    mul_nonneg_iff_of_pos_left ht]

theorem tri_plane_null {a b : Space} (h : cross a b ≠ 0) :
    volume {y : Space | triple a b y = 0} = 0 := by
  have hset : {y : Space | triple a b y = 0} = {y : Space | inner ℝ (cross a b) y = 0} := by
    ext y
    have e : triple a b y = inner ℝ (cross a b) y := by
      simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2]
      ring
    simp only [mem_setOf_eq, e]
  rw [hset]
  exact volume_plane h

theorem mu_coneT {a b c : Space} (hD : 0 < triple a b c) : mu (coneT a b c) = mu (tri a b c) := by
  have n1 : cross b c ≠ 0 := fun h => hD.ne' (by
    have : triple a b c = inner ℝ (cross b c) a := rfl
    rw [this, h, inner_zero_left])
  have n2 : cross c a ≠ 0 := fun h => hD.ne' (by
    have : triple a b c = inner ℝ (cross c a) b := by tr
    rw [this, h, inner_zero_left])
  have n3 : cross a b ≠ 0 := fun h => hD.ne' (by
    have : triple a b c = inner ℝ (cross a b) c := by tr
    rw [this, h, inner_zero_left])
  unfold mu
  congr 1
  apply le_antisymm
  · have hsub : coneT a b c ∩ ball 0 1 ⊆ (tri a b c ∩ ball 0 1) ∪
        ({y | triple b c y = 0} ∪ {y | triple c a y = 0} ∪ {y | triple a b y = 0}) := by
      rintro y ⟨⟨h1, h2, h3⟩, hb⟩
      by_cases hy : 0 < triple b c y ∧ 0 < triple c a y ∧ 0 < triple a b y
      · exact Or.inl ⟨hy, hb⟩
      · right
        by_contra hcon
        simp only [mem_union, mem_setOf_eq, not_or] at hcon
        obtain ⟨⟨k1, k2⟩, k3⟩ := hcon
        exact hy ⟨lt_of_le_of_ne h1 (Ne.symm k1), lt_of_le_of_ne h2 (Ne.symm k2),
          lt_of_le_of_ne h3 (Ne.symm k3)⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [measure_union_null (measure_union_null (tri_plane_null n1) (tri_plane_null n2))
      (tri_plane_null n3), add_zero]
  · exact measure_mono (fun y hy => ⟨⟨hy.1.1.le, hy.1.2.1.le, hy.1.2.2.le⟩, hy.2⟩)

/-- The volume of a cone at `u` in the ball at `u` of radius `ε`. -/
theorem cone_ball_vol {K : Set Space} (hK : ∀ (t : ℝ) (y : Space), 0 < t → (t • y ∈ K ↔ y ∈ K))
    (u : Space) {ε : ℝ} (hε : 0 < ε) :
    (volume ({x | x - u ∈ K} ∩ ball u ε)).toReal = ε ^ 3 * mu K := by
  have hset : {x | x - u ∈ K} ∩ ball u ε = AffineMap.homothety u ε ''
      ((fun z => -u + z) ⁻¹' (K ∩ ball 0 1)) := by
    ext x
    constructor
    · rintro ⟨hxK, hxb⟩
      refine ⟨u + ε⁻¹ • (x - u), ⟨?_, ?_⟩, ?_⟩
      · show -u + (u + ε⁻¹ • (x - u)) ∈ K
        rw [neg_add_cancel_left, hK _ _ (inv_pos.2 hε)]
        exact hxK
      · show -u + (u + ε⁻¹ • (x - u)) ∈ ball (0 : Space) 1
        rw [neg_add_cancel_left, mem_ball, dist_zero_right, norm_smul, norm_inv,
          Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε, mul_one, ← dist_eq_norm]
        exact hxb
      · rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left,
          smul_inv_smul₀ hε.ne', sub_add_cancel]
    · rintro ⟨z, ⟨hzK, hzb⟩, rfl⟩
      have hzK' : -u + z ∈ K := hzK
      have hzb' : -u + z ∈ ball (0 : Space) 1 := hzb
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      have ez : -u + z = z - u := by abel
      rw [ez] at hzK' hzb'
      constructor
      · show ε • (z - u) + u - u ∈ K
        rw [add_sub_cancel_right, hK _ _ hε]
        exact hzK'
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hε.le]
        rw [mem_ball, dist_zero_right] at hzb'
        calc ε * ‖z - u‖ < ε * 1 := mul_lt_mul_of_pos_left hzb' hε
          _ = ε := mul_one ε
  rw [hset, Measure.addHaar_image_homothety, finrank_space, measure_preimage_add,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hε 3)]
  rfl

/-- The solid angle of a set that is a cone near `u`. -/
theorem sol_of_cone {X K : Set Space} (hK : ∀ (t : ℝ) (y : Space), 0 < t → (t • y ∈ K ↔ y ∈ K))
    {u : Space} (hm : NullMeasurableSet X volume) {ε : ℝ} (hε : 0 < ε)
    (hloc : X ∩ ball u ε = {x | x - u ∈ K} ∩ ball u ε) : sol u X = 3 * mu K := by
  have hrad : radial ε u (X ∩ ball u ε) := by
    rw [hloc]
    refine ⟨inter_subset_right, fun w hw t ht htw => ⟨?_, ?_⟩⟩
    · show u + t • w - u ∈ K
      rw [add_sub_cancel_left, hK _ _ ht]
      have h1 : u + w - u ∈ K := hw.1
      rwa [add_sub_cancel_left] at h1
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      exact htw
  have h := sol_spec hε ⟨hm.inter measurableSet_ball.nullMeasurableSet,
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne⟩ hrad
  rw [h]
  unfold holVol
  rw [hloc, cone_ball_vol hK u hε, mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 3 hε.ne')]

set_option maxHeartbeats 1600000 in
/-- The convex hull of four points that are not in a plane is a cone near each of them. -/
theorem hull_eq_cone_near {u u1 u2 u3 : Space} (hD : 0 < triple (u1 - u) (u2 - u) (u3 - u)) :
    ∃ ε > 0, convexHull ℝ ({u, u1, u2, u3} : Set Space) ∩ ball u ε =
      {x | x - u ∈ coneT (u1 - u) (u2 - u) (u3 - u)} ∩ ball u ε := by
  obtain ⟨a, hae⟩ : ∃ a, a = u1 - u := ⟨_, rfl⟩
  obtain ⟨b, hbe⟩ : ∃ b, b = u2 - u := ⟨_, rfl⟩
  obtain ⟨c, hce⟩ : ∃ c, c = u3 - u := ⟨_, rfl⟩
  rw [← hae, ← hbe, ← hce] at hD ⊢
  obtain ⟨D, hDe⟩ : ∃ D, D = triple a b c := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ‖cross b c + cross c a + cross a b‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact norm_nonneg _
  have hD' : 0 < D := by rw [hDe]; exact hD
  refine ⟨D / (1 + N), div_pos hD' (by linarith), ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hb'⟩
    refine ⟨?_, hb'⟩
    have hsub : convexHull ℝ ({u, u1, u2, u3} : Set Space) ⊆ {x | x - u ∈ coneT a b c} := by
      refine convexHull_min ?_ ?_
      · intro z hz
        rcases hz with hz | hz | hz | hz
        · show z - u ∈ coneT a b c
          rw [hz, sub_self]
          exact ⟨le_of_eq (by tr), le_of_eq (by tr), le_of_eq (by tr)⟩
        · show z - u ∈ coneT a b c
          rw [hz, ← hae]
          exact ⟨by rw [← triple_rot]; exact hD.le, le_of_eq (by tr), le_of_eq (by tr)⟩
        · show z - u ∈ coneT a b c
          rw [hz, ← hbe]
          exact ⟨le_of_eq (by tr), by rw [← triple_rot, ← triple_rot]; exact hD.le,
            le_of_eq (by tr)⟩
        · show z - u ∈ coneT a b c
          rw [mem_singleton_iff.1 hz, ← hce]
          exact ⟨le_of_eq (by tr), le_of_eq (by tr), hD.le⟩
      · intro x hx y hy s t hs ht hst
        have e : s • x + t • y - u = s • (x - u) + t • (y - u) := by
          have : t = 1 - s := by linarith
          rw [this]
          module
        show s • x + t • y - u ∈ coneT a b c
        rw [e]
        obtain ⟨x1, x2, x3⟩ := hx
        obtain ⟨y1, y2, y3⟩ := hy
        refine ⟨?_, ?_, ?_⟩ <;> rw [triple_combo]
        · exact add_nonneg (mul_nonneg hs x1) (mul_nonneg ht y1)
        · exact add_nonneg (mul_nonneg hs x2) (mul_nonneg ht y2)
        · exact add_nonneg (mul_nonneg hs x3) (mul_nonneg ht y3)
    exact hsub hx
  · rintro ⟨hx, hb'⟩
    refine ⟨?_, hb'⟩
    obtain ⟨y, hy⟩ : ∃ y, y = x - u := ⟨_, rfl⟩
    have hx' : y ∈ coneT a b c := by rw [hy]; exact hx
    obtain ⟨h1, h2, h3⟩ := hx'
    have hcr := tri_expand a b c y
    rw [← hDe] at hcr
    have hD0 : D ≠ 0 := hD'.ne'
    obtain ⟨β, hβe⟩ : ∃ β, β = D⁻¹ * triple b c y := ⟨_, rfl⟩
    obtain ⟨γ, hγe⟩ : ∃ γ, γ = D⁻¹ * triple c a y := ⟨_, rfl⟩
    obtain ⟨δ, hδe⟩ : ∃ δ, δ = D⁻¹ * triple a b y := ⟨_, rfl⟩
    have hβ : 0 ≤ β := by rw [hβe]; exact mul_nonneg (inv_pos.2 hD').le h1
    have hγ : 0 ≤ γ := by rw [hγe]; exact mul_nonneg (inv_pos.2 hD').le h2
    have hδ : 0 ≤ δ := by rw [hδe]; exact mul_nonneg (inv_pos.2 hD').le h3
    have hyv : y = β • a + γ • b + δ • c := by
      have : y = D⁻¹ • (D • y) := (inv_smul_smul₀ hD0 _).symm
      rw [this, hcr, smul_add, smul_add, smul_smul, smul_smul, smul_smul, ← hβe, ← hγe, ← hδe]
    have hsum : β + γ + δ ≤ 1 := by
      have e : (β + γ + δ) * D = inner ℝ (cross b c + cross c a + cross a b) y := by
        have e1 : (β + γ + δ) * D = triple b c y + triple c a y + triple a b y := by
          rw [hβe, hγe, hδe]
          field_simp
        rw [e1]
        tr
      have hle := abs_real_inner_le_norm (cross b c + cross c a + cross a b) y
      rw [← hN] at hle
      rw [mem_ball, dist_eq_norm, ← hy, lt_div_iff₀ (by linarith)] at hb'
      have h4 := le_abs_self (inner ℝ (cross b c + cross c a + cross a b) y)
      have hny := norm_nonneg y
      by_contra hcon
      push Not at hcon
      have h5 := mul_lt_mul_of_pos_right hcon hD'
      linarith
    have hxe : x = (1 - β - γ - δ) • u + β • u1 + γ • u2 + δ • u3 := by
      have hx2 : x = u + y := by rw [hy]; abel
      rw [hx2, hyv, hae, hbe, hce]
      module
    have hcv := convex_convexHull ℝ ({u, u1, u2, u3} : Set Space)
    have hm : ∀ i : Fin 4, ![u, u1, u2, u3] i ∈ convexHull ℝ ({u, u1, u2, u3} : Set Space) := by
      intro i
      refine subset_convexHull ℝ _ ?_
      fin_cases i <;> simp
    have hw : ∀ i : Fin 4, 0 ≤ ![1 - β - γ - δ, β, γ, δ] i := by
      intro i
      fin_cases i
      · show 0 ≤ 1 - β - γ - δ
        linarith
      · exact hβ
      · exact hγ
      · exact hδ
    have hsum1 : (1 - β - γ - δ) + β + γ + δ = 1 := by ring
    have := hcv.sum_mem (t := Finset.univ) (w := ![1 - β - γ - δ, β, γ, δ])
      (z := ![u, u1, u2, u3]) (fun i _ => hw i) (by rw [Fin.sum_univ_four]; exact hsum1)
      (fun i _ => hm i)
    rw [Fin.sum_univ_four] at this
    rw [hxe]
    exact this

theorem dihV_swap' (u v a b : Space) : dihV u v a b = dihV u v b a := by
  rw [dihV_origin, dihV_origin u v b a, dihV_swap]

theorem sol_tetra_pos {u u1 u2 u3 : Space} (hD : 0 < triple (u1 - u) (u2 - u) (u3 - u)) :
    sol u (convexHull ℝ ({u, u1, u2, u3} : Set Space)) =
      dihV u u1 u2 u3 + dihV u u2 u3 u1 + dihV u u3 u1 u2 - π := by
  obtain ⟨ε, hε, hloc⟩ := hull_eq_cone_near hD
  have hm := (convex_convexHull ℝ ({u, u1, u2, u3} : Set Space)).nullMeasurableSet (μ := volume)
  have hDa : 0 < triple (u2 - u) (u3 - u) (u1 - u) := by rw [← triple_rot]; exact hD
  have hDb : 0 < triple (u3 - u) (u1 - u) (u2 - u) := by rw [← triple_rot]; exact hDa
  rw [sol_of_cone (fun t y ht => coneT_smul ht) hm hε hloc, mu_coneT hD, girard hD,
    azim_dihV hD, azim_dihV hDa, azim_dihV hDb, dihV_origin u u1 u2 u3, dihV_origin u u2 u3 u1,
    dihV_origin u u3 u1 u2]
  ring

/-- The solid angle of a tetrahedron at a vertex (Girard). -/
theorem sol_tetra {u u1 u2 u3 : Space} (hD : triple (u1 - u) (u2 - u) (u3 - u) ≠ 0) :
    sol u (convexHull ℝ ({u, u1, u2, u3} : Set Space)) =
      dihV u u1 u2 u3 + dihV u u2 u3 u1 + dihV u u3 u1 u2 - π := by
  rcases lt_or_gt_of_ne hD with h | h
  · have h' : 0 < triple (u1 - u) (u3 - u) (u2 - u) := by rw [triple_swap]; linarith
    have := sol_tetra_pos h'
    rw [pair_comm u2 u3, this, dihV_swap' u u1 u3 u2, dihV_swap' u u3 u2 u1,
      dihV_swap' u u2 u1 u3]
    ring
  · exact sol_tetra_pos h

/-- The dihedral angle, from the distances. -/
theorem dihV_dih_y {u v a b : Space} (hD : triple (v - u) (a - u) (b - u) ≠ 0) :
    dihV u v a b = Flyspeck.dih_y (dist u v) (dist u a) (dist u b) (dist a b) (dist v b)
      (dist v a) := by
  rw [dihV_origin, dihV_eq_dih_y hD]
  simp only [dist_sub_right, ← dist_eq_norm]
  rw [dist_comm v u, dist_comm a u, dist_comm b u]

/-- The solid angle of a tetrahedron at a vertex, from the distances. -/
theorem sol_tetra_y {u u1 u2 u3 : Space} (hD : triple (u1 - u) (u2 - u) (u3 - u) ≠ 0) :
    sol u (convexHull ℝ ({u, u1, u2, u3} : Set Space)) =
      Flyspeck.sol_y (dist u u1) (dist u u2) (dist u u3) (dist u2 u3) (dist u1 u3)
        (dist u1 u2) := by
  have hDa : triple (u2 - u) (u3 - u) (u1 - u) ≠ 0 := by rw [← triple_rot]; exact hD
  have hDb : triple (u3 - u) (u1 - u) (u2 - u) ≠ 0 := by rw [← triple_rot]; exact hDa
  unfold Flyspeck.sol_y
  rw [sol_tetra hD, dihV_dih_y hD, dihV_dih_y hDa, dihV_dih_y hDb, dist_comm u3 u1,
    dist_comm u2 u1, dist_comm u3 u2]

end Kepler.Sample
