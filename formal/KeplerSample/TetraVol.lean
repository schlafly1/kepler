/-
The first half of the main statement, stage 21: the volume of a tetrahedron (for the cells
`mcell4` and `mcell3` of `TSKAJXY`; Flyspeck has it as `VOLUME_OF_TETRAHEDRON`).

* `volume_ordSimplex_one`: the simplex `0 ≤ x 0 ≤ x 1 ≤ x 2 ≤ 1` has the volume `1 / 6` (the unit
  cube is the union of the six simplices of the orders of the coordinates);
* `vol_tetra0`: `vol (convexHull {0, a, b, c}) = |triple a b c| / 6`;
* `vol_tetra`: the same for `convexHull {u0, u1, u2, u3}`;
* `vol_tetra_y`: the volume as `vol_y` of the six distances.
-/
import KeplerSample.Tskajxy1

namespace Kepler.Sample
open Metric Set MeasureTheory Real

/-- The simplex of the points of the unit cube with the coordinates in the order of `σ`. -/
def ordSimplex (σ : Equiv.Perm (Fin 3)) : Set Space :=
  {x | 0 ≤ x (σ 0) ∧ x (σ 0) ≤ x (σ 1) ∧ x (σ 1) ≤ x (σ 2) ∧ x (σ 2) ≤ 1}

def unitCube : Set Space := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

theorem volume_unitCube : volume unitCube = 1 := by
  have hset : unitCube = (WithLp.ofLp : Space → (Fin 3 → ℝ)) ⁻¹' Icc 0 1 := by
    ext x
    simp only [unitCube, mem_setOf_eq, mem_preimage, mem_Icc, Pi.le_def, Pi.zero_apply,
      Pi.one_apply]
    exact forall_and
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

theorem convex_ordSimplex (σ : Equiv.Perm (Fin 3)) : Convex ℝ (ordSimplex σ) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x0, x1, x2, x3⟩ := hx
  obtain ⟨y0, y1, y2, y3⟩ := hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · have := mul_nonneg ha x0
    have := mul_nonneg hb y0
    linarith
  · have := mul_le_mul_of_nonneg_left x1 ha
    have := mul_le_mul_of_nonneg_left y1 hb
    linarith
  · have := mul_le_mul_of_nonneg_left x2 ha
    have := mul_le_mul_of_nonneg_left y2 hb
    linarith
  · have := mul_le_mul_of_nonneg_left x3 ha
    have := mul_le_mul_of_nonneg_left y3 hb
    linarith

theorem ordSimplex_eq (σ : Equiv.Perm (Fin 3)) :
    ordSimplex σ = (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm) ⁻¹' ordSimplex 1 := by
  ext x
  exact Iff.rfl

theorem volume_ordSimplex (σ : Equiv.Perm (Fin 3)) :
    volume (ordSimplex σ) = volume (ordSimplex 1) := by
  rw [ordSimplex_eq σ]
  exact (LinearIsometryEquiv.measurePreserving _).measure_preimage
    ((convex_ordSimplex 1).nullMeasurableSet (μ := volume))

theorem coord_eq_null {i j : Fin 3} (hij : i ≠ j) : volume {x : Space | x i = x j} = 0 := by
  have hN : (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1 : Space) ≠ 0 := by
    intro h
    have := congrArg (fun v : Space => v i) h
    simp [hij] at this
  have hset : {x : Space | x i = x j} = {y : Space | inner ℝ
      (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1 : Space) y = 0} := by
    ext x
    simp [inner_sub_left, EuclideanSpace.inner_single_left, sub_eq_zero]
  rw [hset]
  exact volume_plane hN

theorem cube_eq : unitCube =
    ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))), ordSimplex σ := by
  ext x
  simp only [mem_iUnion, Finset.mem_univ, exists_prop, true_and]
  constructor
  · intro hx
    refine ⟨Tuple.sort (fun i => x i), ?_⟩
    have hm := Tuple.monotone_sort (fun i => x i)
    exact ⟨(hx _).1, hm (show (0 : Fin 3) ≤ 1 by decide), hm (show (1 : Fin 3) ≤ 2 by decide),
      (hx _).2⟩
  · rintro ⟨σ, h0, h1, h2, h3⟩ i
    have key : ∀ j : Fin 3, 0 ≤ x (σ j) ∧ x (σ j) ≤ 1 := fun j => match j with
      | 0 => ⟨h0, by linarith⟩
      | 1 => ⟨by linarith, by linarith⟩
      | 2 => ⟨by linarith, h3⟩
    have := key (σ.symm i)
    rwa [Equiv.apply_symm_apply] at this

theorem ordSimplex_inter_null {σ τ : Equiv.Perm (Fin 3)} (h : σ ≠ τ) :
    volume (ordSimplex σ ∩ ordSimplex τ) = 0 := by
  have hsub : ordSimplex σ ∩ ordSimplex τ ⊆
      {x : Space | x 0 = x 1} ∪ {x : Space | x 0 = x 2} ∪ {x : Space | x 1 = x 2} := by
    rintro x ⟨⟨-, a1, a2, -⟩, ⟨-, b1, b2, -⟩⟩
    by_contra hcon
    simp only [mem_union, mem_setOf_eq, not_or] at hcon
    obtain ⟨⟨h01, h02⟩, h12⟩ := hcon
    have hinj : ∀ i j : Fin 3, x i = x j → i = j := fun i j => match i, j with
      | 0, 0 => fun _ => rfl
      | 0, 1 => fun e => absurd e h01
      | 0, 2 => fun e => absurd e h02
      | 1, 0 => fun e => absurd e.symm h01
      | 1, 1 => fun _ => rfl
      | 1, 2 => fun e => absurd e h12
      | 2, 0 => fun e => absurd e.symm h02
      | 2, 1 => fun e => absurd e.symm h12
      | 2, 2 => fun _ => rfl
    have kσ : ∀ j : Fin 3, x (σ 0) ≤ x (σ j) ∧ x (σ j) ≤ x (σ 2) := fun j => match j with
      | 0 => ⟨le_rfl, a1.trans a2⟩
      | 1 => ⟨a1, a2⟩
      | 2 => ⟨a1.trans a2, le_rfl⟩
    have kτ : ∀ j : Fin 3, x (τ 0) ≤ x (τ j) ∧ x (τ j) ≤ x (τ 2) := fun j => match j with
      | 0 => ⟨le_rfl, b1.trans b2⟩
      | 1 => ⟨b1, b2⟩
      | 2 => ⟨b1.trans b2, le_rfl⟩
    have e0 : σ 0 = τ 0 := by
      have p := (kσ (σ.symm (τ 0))).1
      rw [Equiv.apply_symm_apply] at p
      have q := (kτ (τ.symm (σ 0))).1
      rw [Equiv.apply_symm_apply] at q
      exact hinj _ _ (le_antisymm p q)
    have e2 : σ 2 = τ 2 := by
      have p := (kσ (σ.symm (τ 2))).2
      rw [Equiv.apply_symm_apply] at p
      have q := (kτ (τ.symm (σ 2))).2
      rw [Equiv.apply_symm_apply] at q
      exact hinj _ _ (le_antisymm q p)
    have e1 : σ 1 = τ 1 := by
      have n1 := Fin.val_ne_of_ne (σ.injective.ne (show (1 : Fin 3) ≠ 0 by decide))
      have n2 := Fin.val_ne_of_ne (σ.injective.ne (show (1 : Fin 3) ≠ 2 by decide))
      have n3 := Fin.val_ne_of_ne (τ.injective.ne (show (1 : Fin 3) ≠ 0 by decide))
      have n4 := Fin.val_ne_of_ne (τ.injective.ne (show (1 : Fin 3) ≠ 2 by decide))
      have n5 := Fin.val_ne_of_ne (σ.injective.ne (show (0 : Fin 3) ≠ 2 by decide))
      rw [Fin.ext_iff] at e0 e2 ⊢
      have := (σ 0).isLt
      have := (σ 1).isLt
      have := (σ 2).isLt
      have := (τ 1).isLt
      omega
    exact h (Equiv.ext fun i => match i with
      | 0 => e0
      | 1 => e1
      | 2 => e2)
  exact measure_mono_null hsub (measure_union_null (measure_union_null
    (coord_eq_null (by decide)) (coord_eq_null (by decide))) (coord_eq_null (by decide)))

theorem volume_ordSimplex_one : (volume (ordSimplex 1)).toReal = 1 / 6 := by
  have h := measure_biUnion_finset₀ (μ := (volume : Measure Space))
    (s := (Finset.univ : Finset (Equiv.Perm (Fin 3)))) (f := ordSimplex)
    (fun σ _ τ _ hne => ordSimplex_inter_null hne)
    (fun σ _ => (convex_ordSimplex σ).nullMeasurableSet (μ := volume))
  rw [← cube_eq, volume_unitCube, Finset.sum_congr rfl (fun σ _ => volume_ordSimplex σ),
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h
  have h6 : ((Nat.factorial 3 : ℕ) : ENNReal) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_one, ENNReal.toReal_ofNat] at this
  linarith

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- The linear map with the columns `p`, `q`, `r`. -/
noncomputable def colMap (p q r : Space) : Space →ₗ[ℝ] Space where
  toFun x := x 0 • p + x 1 • q + x 2 • r
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]

theorem colMap_apply (p q r x : Space) : colMap p q r x = x 0 • p + x 1 • q + x 2 • r := rfl

theorem det_colMap (p q r : Space) : LinearMap.det (colMap p q r) = triple p q r := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, colMap_apply, triple_coord] <;> ring

theorem hull_eq_image (a b c : Space) :
    convexHull ℝ ({0, a, b, c} : Set Space) = colMap (a - b) (b - c) c '' ordSimplex 1 := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ((convex_ordSimplex 1).linear_image _)
    rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp [ordSimplex], by simp⟩
    · exact ⟨!₂[1, 1, 1], by simp [ordSimplex], by simp [colMap_apply]⟩
    · exact ⟨!₂[0, 1, 1], by simp [ordSimplex], by simp [colMap_apply]⟩
    · exact ⟨!₂[0, 0, 1], by simp [ordSimplex], by simp [colMap_apply]⟩
  · rintro _ ⟨x, ⟨h0, h1, h2, h3⟩, rfl⟩
    have h0' : 0 ≤ x 0 := h0
    have h1' : x 0 ≤ x 1 := h1
    have h2' : x 1 ≤ x 2 := h2
    have h3' : x 2 ≤ 1 := h3
    have key : ∑ i : Fin 4, (![1 - x 2, x 0, x 1 - x 0, x 2 - x 1] : Fin 4 → ℝ) i •
        (![0, a, b, c] : Fin 4 → Space) i ∈ convexHull ℝ ({0, a, b, c} : Set Space) := by
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ (fun i _ => ?_)
      · fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_four]
      · apply subset_convexHull
        fin_cases i <;> simp
    have e : colMap (a - b) (b - c) c x =
        ∑ i : Fin 4, (![1 - x 2, x 0, x 1 - x 0, x 2 - x 1] : Fin 4 → ℝ) i •
          (![0, a, b, c] : Fin 4 → Space) i := by
      simp [Fin.sum_univ_four, colMap_apply] <;> module
    rw [e]
    exact key

/-- The volume of a tetrahedron with a vertex at the origin. -/
theorem vol_tetra0 (a b c : Space) :
    vol (convexHull ℝ ({0, a, b, c} : Set Space)) = |triple a b c| / 6 := by
  have ht : triple (a - b) (b - c) c = triple a b c := by tr
  unfold vol
  rw [hull_eq_image, Measure.addHaar_image_linearMap, det_colMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), volume_ordSimplex_one, ht]
  ring

/-- The volume of a tetrahedron. -/
theorem vol_tetra (u0 u1 u2 u3 : Space) :
    vol (convexHull ℝ ({u0, u1, u2, u3} : Set Space)) =
      |triple (u1 - u0) (u2 - u0) (u3 - u0)| / 6 := by
  have hset : (fun h => u0 + h) ⁻¹' convexHull ℝ ({u0, u1, u2, u3} : Set Space) =
      convexHull ℝ ({0, u1 - u0, u2 - u0, u3 - u0} : Set Space) := by
    apply Subset.antisymm
    · have hsub : convexHull ℝ ({u0, u1, u2, u3} : Set Space) ⊆
          (fun y => -u0 + y) ⁻¹' convexHull ℝ ({0, u1 - u0, u2 - u0, u3 - u0} : Set Space) := by
        refine convexHull_min ?_ ((convex_convexHull ℝ _).translate_preimage_right _)
        rintro z (rfl | rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp [neg_add_eq_sub])
        · exact subset_convexHull ℝ _ (by simp [neg_add_eq_sub])
        · exact subset_convexHull ℝ _ (by simp [neg_add_eq_sub])
      intro x hx
      have := hsub hx
      rwa [mem_preimage, neg_add_cancel_left] at this
    · refine convexHull_min ?_ ((convex_convexHull ℝ _).translate_preimage_right _)
      rintro z (rfl | rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
  rw [← vol_tetra0, ← hset]
  unfold vol
  rw [measure_preimage_add]

/-- The volume of a tetrahedron, from the six distances. -/
theorem vol_tetra_y (u0 u1 u2 u3 : Space) :
    vol (convexHull ℝ ({u0, u1, u2, u3} : Set Space)) =
      Flyspeck.vol_y (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3) (dist u1 u3)
        (dist u1 u2) := by
  have hd := delta_y_triple (u1 - u0) (u2 - u0) (u3 - u0)
  simp only [dist_sub_right, ← dist_eq_norm] at hd
  rw [dist_comm u1 u0, dist_comm u2 u0, dist_comm u3 u0] at hd
  rw [vol_tetra]
  show _ = Flyspeck.hsqrt (Flyspeck.delta_y (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
    (dist u1 u3) (dist u1 u2)) / 12
  rw [hd, hsqrt_of_nonneg (by positivity)]
  have hs : √(4 * triple (u1 - u0) (u2 - u0) (u3 - u0) ^ 2) =
      2 * |triple (u1 - u0) (u2 - u0) (u3 - u0)| := by
    rw [show 4 * triple (u1 - u0) (u2 - u0) (u3 - u0) ^ 2 =
      (2 * |triple (u1 - u0) (u2 - u0) (u3 - u0)|) ^ 2 by rw [mul_pow, sq_abs]; norm_num,
      Real.sqrt_sq (by positivity)]
  rw [hs]
  ring

end Kepler.Sample
