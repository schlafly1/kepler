/-
The first half of the main statement, stage 24: a wedge and a solid of revolution about its
axis (towards the 2-cells of `TSKAJXY`, `packing/TSKAJXY3.hl`).

A wedge of angle `θ` cuts from a solid of revolution about its axis the part `θ / (2 π)` of the
volume. The proof is that of `mu_wedge` (`KeplerSample/Girard.lean`), with the unit ball replaced
by a set that the rotations about the axis keep: the volume of the part in a standard wedge is
additive in the angle, and an additive nonnegative function is linear.

* `AxialInv B`: the isometries that keep the third coordinate keep `B`;
* `muB_stdLune`: the volume of the part of `B` in the standard wedge of angle `A`;
* `wedge_frame`: a wedge is the preimage of a standard wedge under an isometry;
* `vol_wedge_rev`: the volume of the part of `{y | (inner y a, ‖y‖) ∈ Q}` in the wedge
  `wedgeT a b c` is `dihV 0 a b c / (2 π)` times the volume of the set.
The proofs are not Flyspeck's.
-/
import KeplerSample.Wedge

namespace Kepler.Sample
open Set Function Real MeasureTheory Metric

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- The isometries that keep the third coordinate keep `B`. -/
def AxialInv (B : Set Space) : Prop :=
  ∀ L : Space ≃ₗᵢ[ℝ] Space, (∀ y, (L y) 2 = y 2) → L ⁻¹' B = B

/-- The volume of the part of `S` in `B`. -/
noncomputable def muB (B S : Set Space) : ℝ := (volume (S ∩ B)).toReal

theorem muB_ne_top {B : Set Space} (hBf : volume B ≠ ⊤) (S : Set Space) : volume (S ∩ B) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt hBf.lt_top).ne

theorem muB_nonneg (B S : Set Space) : 0 ≤ muB B S := ENNReal.toReal_nonneg

theorem muB_iso {B : Set Space} (hBm : MeasurableSet B) (hinv : AxialInv B)
    (L : Space ≃ₗᵢ[ℝ] Space) (hL : ∀ y, (L y) 2 = y 2) {S : Set Space} (hS : MeasurableSet S) :
    muB B (L ⁻¹' S) = muB B S := by
  unfold muB
  have hpre : L ⁻¹' S ∩ B = L ⁻¹' (S ∩ B) := by rw [preimage_inter, hinv L hL]
  rw [hpre, (L.measurePreserving).measure_preimage (hS.inter hBm).nullMeasurableSet]

/-- Cutting a set with a plane through the origin. -/
theorem muB_split {B : Set Space} (hBf : volume B ≠ ⊤) (S : Set Space) (φ : Space → ℝ)
    {N : Space} (hN : N ≠ 0) (hφ : ∀ y, φ y = inner ℝ N y) :
    muB B S = muB B (S ∩ {y | 0 < φ y}) + muB B (S ∩ {y | φ y < 0}) := by
  have hcont : Continuous φ := by
    have : φ = fun y => inner ℝ N y := funext hφ
    rw [this]; fun_prop
  have hP : MeasurableSet {y | 0 < φ y} := (isOpen_lt continuous_const hcont).measurableSet
  have hZ : volume {y | φ y = 0} = 0 := by
    have : {y | φ y = 0} = {y : Space | inner ℝ N y = 0} := by
      ext y
      show φ y = 0 ↔ inner ℝ N y = 0
      rw [hφ]
    rw [this]; exact volume_plane hN
  unfold muB
  rw [← ENNReal.toReal_add (muB_ne_top hBf _) (muB_ne_top hBf _)]
  congr 1
  have e1 : S ∩ {y | 0 < φ y} ∩ B = (S ∩ B) ∩ {y | 0 < φ y} := inter_right_comm _ _ _
  have e2 : S ∩ {y | φ y < 0} ∩ B = (S ∩ B) ∩ {y | φ y < 0} := inter_right_comm _ _ _
  rw [e1, e2, ← measure_inter_add_diff (S ∩ B) hP]
  congr 1
  apply le_antisymm
  · calc volume ((S ∩ B) \ {y | 0 < φ y})
        ≤ volume ((S ∩ B) ∩ {y | φ y < 0} ∪ {y | φ y = 0}) := measure_mono (by
          rintro y ⟨hy1, hy2⟩
          rcases lt_trichotomy (φ y) 0 with h | h | h
          · exact Or.inl ⟨hy1, h⟩
          · exact Or.inr h
          · exact absurd h hy2)
      _ ≤ volume ((S ∩ B) ∩ {y | φ y < 0}) + volume {y | φ y = 0} := measure_union_le _ _
      _ = _ := by rw [hZ, add_zero]
  · exact measure_mono fun y hy => ⟨hy.1, fun h =>
      lt_asymm (show φ y < 0 from hy.2) (show 0 < φ y from h)⟩

theorem muB_lune_half {B : Set Space} (hBm : MeasurableSet B) (hBf : volume B ≠ ⊤)
    (hinv : AxialInv B) : muB B (stdLune π) = (volume B).toReal / 2 := by
  have hset : stdLune π = {x : Space | 0 < x 1} := by
    ext x
    simp [stdLune]
  have hN : e1 ≠ 0 := by
    intro h
    have := inner_e1 e1
    have h1 : e1 1 = 1 := by simp [e1]
    rw [h1, h, inner_zero_left] at this
    exact zero_ne_one this
  have hsplit := muB_split hBf univ (fun x : Space => x 1) hN
    (fun y => by rw [real_inner_comm, inner_e1])
  rw [univ_inter, univ_inter] at hsplit
  have huniv : muB B univ = (volume B).toReal := by unfold muB; rw [univ_inter]
  obtain ⟨L, hL⟩ := frame_iso (std_frame.rotate π)
  have hneg : {x : Space | x 1 < 0} = L ⁻¹' {x : Space | 0 < x 1} := by
    ext x
    obtain ⟨-, l1, -⟩ := hL x
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_e0, inner_e1,
      sin_pi, cos_pi] at l1
    show x 1 < 0 ↔ 0 < (L x) 1
    rw [l1]
    constructor <;> intro h <;> linarith
  have hm : MeasurableSet {x : Space | 0 < x 1} := by
    rw [← hset]; exact measurableSet_stdLune π
  rw [hneg, muB_iso hBm hinv L (fun y => by rw [(hL y).2.2, inner_e2]) hm, huniv] at hsplit
  rw [hset]; linarith

theorem muB_lune_add {B : Set Space} (hBm : MeasurableSet B) (hBf : volume B ≠ ⊤)
    (hinv : AxialInv B) {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (hAC : A + C ≤ π) :
    muB B (stdLune (A + C)) = muB B (stdLune A) + muB B (stdLune C) := by
  have hsA : 0 < sin A := sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsC : 0 < sin C := sin_pos_of_pos_of_lt_pi hC (by linarith)
  have hsAC : 0 ≤ sin (A + C) := sin_nonneg_of_nonneg_of_le_pi (by linarith) hAC
  have hrel : ∀ x : Space, sin A * (x 0 * sin (A + C) - x 1 * cos (A + C)) =
      sin (A + C) * (x 0 * sin A - x 1 * cos A) + sin C * x 1 := by
    intro x
    rw [sin_add, cos_add]
    linear_combination (x 1 * sin C) * sin_sq_add_cos_sq A
  have hφ : ∀ y : Space, y 0 * sin A - y 1 * cos A = inner ℝ (sin A • e0 - cos A • e1) y := by
    intro y
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm, inner_e0,
      real_inner_comm, inner_e1]
    ring
  have hN : sin A • e0 - cos A • e1 ≠ 0 := by
    intro h
    have := hφ e0
    rw [h, inner_zero_left] at this
    simp [e0] at this
    exact hsA.ne' this
  rw [muB_split hBf (stdLune (A + C)) (fun x => x 0 * sin A - x 1 * cos A) hN hφ]
  obtain ⟨L, hL⟩ := frame_iso (std_frame.rotate A)
  have h1 : stdLune (A + C) ∩ {y | 0 < y 0 * sin A - y 1 * cos A} = stdLune A := by
    ext x
    constructor
    · rintro ⟨⟨u, -⟩, v⟩
      exact ⟨u, v⟩
    · rintro ⟨u, v⟩
      have hv : 0 < x 0 * sin A - x 1 * cos A := v
      have hu : 0 < x 1 := u
      have hpos : 0 < sin A * (x 0 * sin (A + C) - x 1 * cos (A + C)) := by
        rw [hrel]; exact add_pos_of_nonneg_of_pos (mul_nonneg hsAC hv.le) (mul_pos hsC hu)
      exact ⟨⟨u, (pos_iff_pos_of_mul_pos hpos).1 hsA⟩, v⟩
  have h2 : stdLune (A + C) ∩ {y | y 0 * sin A - y 1 * cos A < 0} = L ⁻¹' stdLune C := by
    ext x
    obtain ⟨l0, l1, -⟩ := hL x
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_e0, inner_e1] at l0 l1
    have hw2 : (L x) 0 * sin C - (L x) 1 * cos C = x 0 * sin (A + C) - x 1 * cos (A + C) := by
      rw [l0, l1, sin_add, cos_add]; ring
    constructor
    · rintro ⟨⟨u, w⟩, v⟩
      have hv : x 0 * sin A - x 1 * cos A < 0 := v
      refine ⟨?_, ?_⟩
      · show 0 < (L x) 1
        rw [l1]; linarith
      · show 0 < (L x) 0 * sin C - (L x) 1 * cos C
        rw [hw2]; exact w
    · rintro ⟨v', w'⟩
      have hv' : 0 < (L x) 1 := v'
      have hw' : 0 < (L x) 0 * sin C - (L x) 1 * cos C := w'
      rw [l1] at hv'
      rw [hw2] at hw'
      have hv : x 0 * sin A - x 1 * cos A < 0 := by linarith
      have hu : 0 < sin C * x 1 := by
        have := hrel x
        nlinarith [mul_pos hsA hw', mul_nonpos_of_nonneg_of_nonpos hsAC hv.le]
      exact ⟨⟨(pos_iff_pos_of_mul_pos hu).1 hsC, hw'⟩, hv⟩
  rw [h1, h2, muB_iso hBm hinv L (fun y => by rw [(hL y).2.2, inner_e2]) (measurableSet_stdLune C)]

/-- The volume of the part of `B` in the standard wedge of angle `A`. -/
theorem muB_stdLune {B : Set Space} (hBm : MeasurableSet B) (hBf : volume B ≠ ⊤)
    (hinv : AxialInv B) {A : ℝ} (hA : 0 < A) (hAπ : A ≤ π) :
    muB B (stdLune A) = A / (2 * π) * (volume B).toReal := by
  have := additive_linear (h := fun A => muB B (stdLune A)) pi_pos
    (fun a b ha hb hab => muB_lune_add hBm hBf hinv ha hb hab) (fun a _ _ => muB_nonneg _ _)
    A hA hAπ
  rw [show muB B (stdLune A) = A / π * muB B (stdLune π) from this, muB_lune_half hBm hBf hinv]
  field_simp

/-- A wedge is the preimage of a standard wedge under an isometry, and the third coordinate is
the coordinate along the axis. -/
theorem wedge_frame {a b c : Space} (hD : 0 < triple a b c) :
    ∃ L : Space ≃ₗᵢ[ℝ] Space, (∀ y, inner ℝ y a = ‖a‖ * (L y) 2) ∧
      {y | 0 < triple a b y ∧ 0 < triple a y c} = L ⁻¹' stdLune (azim 0 a b c) ∧
      0 < azim 0 a b c ∧ azim 0 a b c < π := by
  obtain ⟨-, hA0, hAπ⟩ := mu_wedge hD
  have hb : ¬ Collinear ℝ {0, a, b} := not_collinear_of_triple hD.ne'
  have hc : ¬ Collinear ℝ {0, a, c} :=
    not_collinear_of_triple (b := c) (c := b) (by rw [triple_swap]; exact neg_ne_zero.2 hD.ne')
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hD.ne' (by tr)
  obtain ⟨a1, a2, a3, hA, hd⟩ := exists_axis_frame (v := 0) (w := a) ha0
  obtain ⟨ψ, r1, r2, hr1, hr2, b1, b2, c1, c2⟩ := azim_polar hA hd hb hc
  simp only [sub_zero] at b1 b2 c1 c2
  obtain ⟨L, hL⟩ := frame_iso (hA.rotate ψ)
  have hda : 0 < dist a 0 := dist_pos.2 ha0
  have hset : {y | 0 < triple a b y ∧ 0 < triple a y c} = L ⁻¹' stdLune (azim 0 a b c) := by
    ext y
    obtain ⟨l0, l1, -⟩ := hL y
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at l0 l1
    have t1 : triple a b y = dist a 0 * r1 * (L y) 1 := by
      rw [frame_triple hA hd b y, b1, b2, l1]; ring
    have t2 : triple a y c = dist a 0 * r2 *
        ((L y) 0 * sin (azim 0 a b c) - (L y) 1 * cos (azim 0 a b c)) := by
      rw [frame_triple hA hd y c, c1, c2, l0, l1, sin_add, cos_add]; ring
    show (0 < triple a b y ∧ 0 < triple a y c) ↔
      (0 < (L y) 1 ∧ 0 < (L y) 0 * sin (azim 0 a b c) - (L y) 1 * cos (azim 0 a b c))
    rw [t1, t2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(pos_iff_pos_of_mul_pos h1).1 (mul_pos hda hr1),
        (pos_iff_pos_of_mul_pos h2).1 (mul_pos hda hr2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos (mul_pos hda hr1) h1, mul_pos (mul_pos hda hr2) h2⟩
  refine ⟨L, fun y => ?_, hset, hA0, hAπ⟩
  have ha : a = ‖a‖ • a3 := by rw [← dist_zero_right, hd, sub_zero]
  rw [(hL y).2.2]
  conv_lhs => rw [ha]
  rw [real_inner_smul_right]

/-- The part of a solid of revolution in a wedge at its axis. -/
theorem vol_wedge_rev {a b c : Space} (hD : 0 < triple a b c) {Q : Set (ℝ × ℝ)}
    (hQ : MeasurableSet Q) (hf : volume {y : Space | (inner ℝ y a, ‖y‖) ∈ Q} ≠ ⊤) :
    (volume (wedgeT a b c ∩ {y : Space | (inner ℝ y a, ‖y‖) ∈ Q})).toReal =
      dihV 0 a b c / (2 * π) * (volume {y : Space | (inner ℝ y a, ‖y‖) ∈ Q}).toReal := by
  obtain ⟨L, hLa, hset, hA0, hAπ⟩ := wedge_frame hD
  obtain ⟨B, hBd⟩ : ∃ B : Set Space, B = {y : Space | (inner ℝ y a, ‖y‖) ∈ Q} := ⟨_, rfl⟩
  obtain ⟨B0, hB0d⟩ : ∃ B0 : Set Space, B0 = {z : Space | (‖a‖ * inner ℝ z e2, ‖z‖) ∈ Q} :=
    ⟨_, rfl⟩
  rw [← hBd] at hf ⊢
  have hcont : Continuous fun z : Space => (‖a‖ * inner ℝ z e2, ‖z‖) := by fun_prop
  have hB0m : MeasurableSet B0 := by rw [hB0d]; exact hcont.measurable hQ
  have hB : B = L ⁻¹' B0 := by
    rw [hBd, hB0d]
    ext y
    show (inner ℝ y a, ‖y‖) ∈ Q ↔ (‖a‖ * inner ℝ (L y) e2, ‖L y‖) ∈ Q
    rw [inner_e2, ← hLa y, LinearIsometryEquiv.norm_map]
  have hinv : AxialInv B0 := by
    intro M hM
    rw [hB0d]
    ext z
    show (‖a‖ * inner ℝ (M z) e2, ‖M z‖) ∈ Q ↔ (‖a‖ * inner ℝ z e2, ‖z‖) ∈ Q
    rw [inner_e2, hM, LinearIsometryEquiv.norm_map, inner_e2]
  have hvol : volume B = volume B0 := by
    rw [hB, L.measurePreserving.measure_preimage hB0m.nullMeasurableSet]
  have hB0f : volume B0 ≠ ⊤ := by rw [← hvol]; exact hf
  have t1 : ∀ y, triple a b y = inner ℝ (cross a b) y := fun y => by tr
  have t2 : ∀ y, triple a y c = inner ℝ (cross c a) y := fun y => by tr
  have hN1 : cross a b ≠ 0 := fun h => hD.ne' (by rw [t1, h, inner_zero_left])
  have hN2 : cross c a ≠ 0 := fun h => hD.ne' (by
    have : triple a b c = inner ℝ (cross c a) b := by tr
    rw [this, h, inner_zero_left])
  have hopen : volume (wedgeT a b c ∩ B) =
      volume ({y | 0 < triple a b y ∧ 0 < triple a y c} ∩ B) := by
    refine le_antisymm ?_ (measure_mono fun y hy => ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2⟩)
    have hsub : wedgeT a b c ∩ B ⊆ ({y | 0 < triple a b y ∧ 0 < triple a y c} ∩ B) ∪
        ({y : Space | inner ℝ (cross a b) y = 0} ∪ {y : Space | inner ℝ (cross c a) y = 0}) := by
      rintro y ⟨⟨h1, h2⟩, hy⟩
      rcases h1.eq_or_lt with h | h
      · right; left
        show inner ℝ (cross a b) y = 0
        rw [← t1]; exact h.symm
      rcases h2.eq_or_lt with h' | h'
      · right; right
        show inner ℝ (cross c a) y = 0
        rw [← t2]; exact h'.symm
      · left
        exact ⟨⟨h, h'⟩, hy⟩
    calc volume (wedgeT a b c ∩ B) ≤ _ := measure_mono hsub
      _ ≤ volume ({y | 0 < triple a b y ∧ 0 < triple a y c} ∩ B) +
          volume ({y : Space | inner ℝ (cross a b) y = 0} ∪
            {y : Space | inner ℝ (cross c a) y = 0}) := measure_union_le _ _
      _ ≤ volume ({y | 0 < triple a b y ∧ 0 < triple a y c} ∩ B) + (0 + 0) := by
          refine add_le_add le_rfl ((measure_union_le _ _).trans ?_)
          rw [volume_plane hN1, volume_plane hN2]
      _ = _ := by rw [add_zero, add_zero]
  have hpre : {y | 0 < triple a b y ∧ 0 < triple a y c} ∩ B =
      L ⁻¹' (stdLune (azim 0 a b c) ∩ B0) := by rw [hset, hB, preimage_inter]
  rw [hopen, hpre, L.measurePreserving.measure_preimage
    ((measurableSet_stdLune _).inter hB0m).nullMeasurableSet, hvol, ← azim_dihV hD]
  exact muB_stdLune hB0m hB0f hinv hA0 hAπ.le

end Kepler.Sample
