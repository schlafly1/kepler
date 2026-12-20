/-
The first half of the main statement, stage 7: `cellBound : CellBound`, and with it
`fcdjdot : FCDJDOT_concl` (Flyspeck's `FCDJDOT`, with `DLWCHEM` and `XULJEPR`).

For points `v` with disjoint caps of the angular radii `θ v`, the points
`cellPt θ v = v / (‖v‖ cos (θ v))` satisfy `CellSys`.  The cell of `cellPt θ v` contains the
cone cut out by the planes that touch the cap of `v` in the directions of its neighbours
(`cellPt_cap`), so that `cone_bound` bounds its solid angle (`cell_area_bound`).  The cells
are disjoint (`sum_mu_cell_le`) and the numbers of neighbours add up to at most `6 n - 12`
(`sum_nbrs_le`).
-/
import KeplerSample.CellFan

namespace Kepler.Sample
open Set Real InnerProductGeometry

/-- The point of the polar polyhedron in the direction of `v`. -/
noncomputable def cellPt (θ : Space → ℝ) (v : Space) : Space := (‖v‖ * cos (θ v))⁻¹ • v

theorem angle_of_inner {v q : Space} {t : ℝ} (hv : v ≠ 0) (hq : ‖q‖ = 1) (ht : 0 ≤ t)
    (htπ : t ≤ π) (h : inner ℝ v q = ‖v‖ * cos t) : angle v q = t := by
  unfold angle
  rw [h, hq, mul_one, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hv), arccos_cos ht htπ]

variable {θ : Space → ℝ}

/-- The cap of `v` is in the closed half space of `v` against `w`. -/
theorem cellPt_cap {v w q : Space} (hv : v ≠ 0) (hw : w ≠ 0) (hθv : 0 < θ v ∧ θ v < π / 2)
    (hθw : 0 < θ w ∧ θ w < π / 2) (hang : θ v + θ w ≤ angle v w) (hq : ‖q‖ = 1)
    (hvq : inner ℝ v q = ‖v‖ * cos (θ v)) :
    inner ℝ (cellPt θ w) q ≤ inner ℝ (cellPt θ v) q := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hCv : 0 < cos (θ v) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθv.2⟩
  have hCw : 0 < cos (θ w) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθw.2⟩
  have hvq' : angle v q = θ v := angle_of_inner hv hq hθv.1.le (by linarith [pi_pos]) hvq
  have htri := angle_le_angle_add_angle v q w
  rw [hvq'] at htri
  have hqw : θ w ≤ angle w q := by rw [angle_comm w q]; linarith
  have hcos : cos (angle w q) ≤ cos (θ w) :=
    cos_le_cos_of_nonneg_of_le_pi hθw.1.le (angle_le_pi _ _) hqw
  have hwq : inner ℝ w q = ‖w‖ * cos (angle w q) := by
    have := cos_angle_mul_norm_mul_norm w q
    rw [hq, mul_one] at this
    linarith
  unfold cellPt
  rw [real_inner_smul_left, real_inner_smul_left, hvq, hwq,
    inv_mul_cancel₀ (mul_pos hnv hCv).ne', inv_mul_le_iff₀ (mul_pos hnw hCw), mul_one]
  exact mul_le_mul_of_nonneg_left hcos hnw.le

theorem cellPt_own {v w : Space} (hv : v ≠ 0) (hw : w ≠ 0) (hθv : 0 < θ v ∧ θ v < π / 2)
    (hθw : 0 < θ w ∧ θ w < π / 2) (hang : θ v + θ w ≤ angle v w) :
    inner ℝ (cellPt θ w) (cellPt θ v) < inner ℝ (cellPt θ v) (cellPt θ v) := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hCv : 0 < cos (θ v) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθv.2⟩
  have hCw : 0 < cos (θ w) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθw.2⟩
  have hSv : 0 < sin (θ v) := sin_pos_of_pos_of_lt_pi hθv.1 (by linarith [pi_pos])
  have hS2 : 0 < sin (θ v + θ w) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have h1 : cos (angle v w) ≤ cos (θ v + θ w) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (angle_le_pi _ _) hang
  have h2 : cos (θ w) = cos (θ v + θ w) * cos (θ v) + sin (θ v + θ w) * sin (θ v) := by
    rw [← cos_sub]; congr 1; ring
  have key : cos (angle v w) * cos (θ v) < cos (θ w) := by
    nlinarith [mul_pos hS2 hSv, mul_le_mul_of_nonneg_right h1 hCv.le]
  have hwv : inner ℝ w v = ‖v‖ * ‖w‖ * cos (angle v w) := by
    have := cos_angle_mul_norm_mul_norm v w
    have e := real_inner_comm v w
    linarith
  have L : inner ℝ (cellPt θ w) (cellPt θ v) = cos (angle v w) / (cos (θ v) * cos (θ w)) := by
    unfold cellPt
    rw [real_inner_smul_left, real_inner_smul_right, hwv]
    field_simp
  have R : inner ℝ (cellPt θ v) (cellPt θ v) = 1 / cos (θ v) ^ 2 := by
    unfold cellPt
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [L, R, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left key hCv]

variable {F : Finset Space}

theorem cellSys_of (hF0 : ∀ v ∈ F, v ≠ 0) (hθ : ∀ v ∈ F, 0 < θ v ∧ θ v < π / 2)
    (hang : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → θ v + θ w ≤ angle v w)
    (hpos : ∀ x : Space, x ≠ 0 → ∃ v ∈ F, 0 < inner ℝ v x) :
    CellSys (F.image (cellPt θ)) := by
  classical
  constructor
  · intro a ha b hb hba
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
    have hvw : v ≠ w := fun e => hba (by rw [e])
    exact cellPt_own (hF0 v hv) (hF0 w hw) (hθ v hv) (hθ w hw) (hang v hv w hw hvw)
  · intro x hx
    obtain ⟨v, hv, hp⟩ := hpos x hx
    refine ⟨cellPt θ v, Finset.mem_image_of_mem _ hv, ?_⟩
    have hC : 0 < cos (θ v) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, (hθ v hv).1], (hθ v hv).2⟩
    unfold cellPt
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.2 (mul_pos (norm_pos_iff.2 (hF0 v hv)) hC)) hp

theorem cellPt_inj (hF0 : ∀ v ∈ F, v ≠ 0) (hθ : ∀ v ∈ F, 0 < θ v ∧ θ v < π / 2)
    (hang : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → θ v + θ w ≤ angle v w) :
    ∀ v ∈ F, ∀ w ∈ F, cellPt θ v = cellPt θ w → v = w := by
  intro v hv w hw e
  by_contra hne
  have := cellPt_own (hF0 v hv) (hF0 w hw) (hθ v hv) (hθ w hw) (hang v hv w hw hne)
  rw [e] at this
  exact lt_irrefl _ this

set_option maxHeartbeats 1000000 in
/-- The solid angle of a cell is at least the area of the regular polygon around the cap with
as many sides as the cell has neighbours. -/
theorem cell_area_bound (hF0 : ∀ v ∈ F, v ≠ 0) (hθ : ∀ v ∈ F, 0 < θ v ∧ θ v < π / 2)
    (hang : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → θ v + θ w ≤ angle v w)
    (hsys : CellSys (F.image (cellPt θ))) {v : Space} (hv : v ∈ F) :
    regArea (cos (θ v)) ((nbrs (F.image (cellPt θ)) (cellPt θ v)).card : ℝ) ≤
      3 * mu (cell (F.image (cellPt θ)) (cellPt θ v)) := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = F.image (cellPt θ) := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g, g = cellPt θ v := ⟨_, rfl⟩
  rw [← hG] at hsys ⊢
  rw [← hgdef]
  have hgG : g ∈ G := by rw [hG, hgdef]; exact Finset.mem_image_of_mem _ hv
  have hv0 := hF0 v hv
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  obtain ⟨hθ0, hθ2⟩ := hθ v hv
  have hC : 0 < cos (θ v) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ2⟩
  have hS : 0 < sin (θ v) := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  obtain ⟨u, hu⟩ : ∃ u, u = (‖v‖)⁻¹ • v := ⟨_, rfl⟩
  have huu : inner ℝ u u = 1 := by
    rw [hu, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  obtain ⟨a1, a2, hA⟩ := exists_frame u huu
  have hgu : g = (cos (θ v))⁻¹ • u := by
    rw [hgdef, hu, smul_smul, ← mul_inv_rev]; rfl
  have hug : u = cos (θ v) • g := by
    rw [hgu, smul_smul, mul_inv_cancel₀ hC.ne', one_smul]
  have hvu : ‖v‖ • u = v := by
    rw [hu, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
  obtain ⟨h11, h22, h33, h12, h13, h23, -⟩ := id hA
  have h31 : inner ℝ u a1 = 0 := by rw [real_inner_comm]; exact h13
  have h32 : inner ℝ u a2 = 0 := by rw [real_inner_comm]; exact h23
  have h21 : inner ℝ a2 a1 = 0 := by rw [real_inner_comm]; exact h12
  have hg1 : inner ℝ g a1 = 0 := by rw [hgu, real_inner_smul_left, h31, mul_zero]
  have hg2 : inner ℝ g a2 = 0 := by rw [hgu, real_inner_smul_left, h32, mul_zero]
  -- the coordinates of the neighbours
  obtain ⟨X, hX⟩ : ∃ X : Space → ℝ, X = fun w' => inner ℝ (w' - g) a1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Space → ℝ, Y = fun w' => inner ℝ (w' - g) a2 := ⟨_, rfl⟩
  have hXv : ∀ w', X w' = inner ℝ (w' - g) a1 := fun w' => by rw [hX]
  have hYv : ∀ w', Y w' = inner ℝ (w' - g) a2 := fun w' => by rw [hY]
  obtain ⟨B, hBdef⟩ : ∃ B : Space → ℝ, B = fun w' => √(X w' ^ 2 + Y w' ^ 2) := ⟨_, rfl⟩
  have hBsq : ∀ w', B w' ^ 2 = X w' ^ 2 + Y w' ^ 2 := fun w' => by
    rw [hBdef]; exact sq_sqrt (by positivity)
  have hBpos : ∀ w' ∈ nbrs G g, 0 < B w' := by
    intro w' hw'
    have hN := mem_nbrs.1 hw'
    have hB0 : 0 ≤ B w' := by rw [hBdef]; exact sqrt_nonneg _
    rcases hB0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hsq := hBsq w'
      rw [← h] at hsq
      have hX0 : X w' = 0 := by nlinarith [sq_nonneg (X w'), sq_nonneg (Y w')]
      have hY0 : Y w' = 0 := by nlinarith [sq_nonneg (X w'), sq_nonneg (Y w')]
      rw [hXv] at hX0
      rw [hYv] at hY0
      have hexp := hA.expand (w' - g)
      rw [hX0, hY0, zero_smul, zero_smul, zero_add, zero_add] at hexp
      have hw'g : w' = (1 + inner ℝ (w' - g) u * cos (θ v)) • g := by
        rw [add_smul, one_smul, mul_smul, ← hug, ← hexp]; abel
      have hcol := collinear_zero_smul g (1 + inner ℝ (w' - g) u * cos (θ v))
      rw [← hw'g] at hcol
      exact hN.not_collinear hsys hcol
  obtain ⟨c, hc⟩ : ∃ c : Space → ℝ, c = fun w' => X w' / B w' := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Space → ℝ, s = fun w' => Y w' / B w' := ⟨_, rfl⟩
  have hcv : ∀ w', c w' = X w' / B w' := fun w' => by rw [hc]
  have hsv : ∀ w', s w' = Y w' / B w' := fun w' => by rw [hs]
  have hcs : ∀ w' ∈ nbrs G g, c w' ^ 2 + s w' ^ 2 = 1 := by
    intro w' hw'
    have hb := hBpos w' hw'
    rw [hcv, hsv, div_pow, div_pow, ← add_div, ← hBsq w']
    exact div_self (pow_ne_zero 2 hb.ne')
  have hXc : ∀ w' ∈ nbrs G g, inner ℝ (w' - g) a1 = B w' * c w' := by
    intro w' hw'
    rw [hcv, ← hXv, mul_div_cancel₀ _ (hBpos w' hw').ne']
  have hYs : ∀ w' ∈ nbrs G g, inner ℝ (w' - g) a2 = B w' * s w' := by
    intro w' hw'
    rw [hsv, ← hYv, mul_div_cancel₀ _ (hBpos w' hw').ne']
  have hspan : ∀ ψ : ℝ, ∃ w' ∈ nbrs G g, 0 < c w' * cos ψ + s w' * sin ψ := by
    intro ψ
    have hn0 : cos ψ • a1 + sin ψ • a2 ≠ 0 := by
      intro h0
      have e1 : inner ℝ (cos ψ • a1 + sin ψ • a2) a1 = cos ψ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]; ring
      have e2 : inner ℝ (cos ψ • a1 + sin ψ • a2) a2 = sin ψ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h12, h22]; ring
      rw [h0, inner_zero_left] at e1 e2
      have := sin_sq_add_cos_sq ψ
      rw [← e1, ← e2] at this
      norm_num at this
    obtain ⟨w', hw', hp⟩ := nbrs_span hsys hgG hn0 (by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hg1, hg2]; ring)
    refine ⟨w', hw', ?_⟩
    have hb := hBpos w' hw'
    have e : inner ℝ w' (cos ψ • a1 + sin ψ • a2) = B w' * (c w' * cos ψ + s w' * sin ψ) := by
      have e0 : inner ℝ w' (cos ψ • a1 + sin ψ • a2) =
          cos ψ * inner ℝ (w' - g) a1 + sin ψ * inner ℝ (w' - g) a2 := by
        simp only [inner_add_right, real_inner_smul_right, inner_sub_left, hg1, hg2]; ring
      rw [e0, hXc w' hw', hYs w' hw']; ring
    rw [e] at hp
    exact (pos_iff_pos_of_mul_pos hp).1 hb
  have hb := cone_bound hA hθ0 hθ2 (nbrs G g) c s hcs hspan
  refine hb.trans (mul_le_mul_of_nonneg_left (mu_mono ?_) (by norm_num))
  rintro y ⟨hZ, hT⟩
  refine nbrs_suffice hsys hgG fun w' hw' => ?_
  have hbpos := hBpos w' hw'
  have hN := mem_nbrs.1 hw'
  obtain ⟨w, hwF, hw'eq⟩ : ∃ w ∈ F, cellPt θ w = w' := by
    have := hN.2.1
    rw [hG] at this
    exact Finset.mem_image.1 this
  have hwv : v ≠ w := by
    rintro rfl
    exact hN.2.2.1 (by rw [hgdef, hw'eq])
  -- the point of the boundary of the cap in the direction of the neighbour
  obtain ⟨q, hq⟩ : ∃ q, q = cos (θ v) • u + sin (θ v) • (c w' • a1 + s w' • a2) := ⟨_, rfl⟩
  have hq1 : inner ℝ q a1 = sin (θ v) * c w' := by
    rw [hq]
    simp only [inner_add_left, real_inner_smul_left, h31, h11, h21]; ring
  have hq2 : inner ℝ q a2 = sin (θ v) * s w' := by
    rw [hq]
    simp only [inner_add_left, real_inner_smul_left, h32, h12, h22]; ring
  have hq3 : inner ℝ q u = cos (θ v) := by
    rw [hq]
    simp only [inner_add_left, real_inner_smul_left, h33, h13, h23]; ring
  have hqn : ‖q‖ = 1 := by
    have h1 : ‖q‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hA.inner_eq q q, hq1, hq2, hq3]
      linear_combination sin (θ v) ^ 2 * hcs w' hw' + sin_sq_add_cos_sq (θ v)
    exact (sq_eq_sq₀ (norm_nonneg q) zero_le_one).1 h1
  have hvq : inner ℝ v q = ‖v‖ * cos (θ v) := by
    calc inner ℝ v q = inner ℝ (‖v‖ • u) q := by rw [hvu]
      _ = ‖v‖ * inner ℝ u q := real_inner_smul_left _ _ _
      _ = ‖v‖ * cos (θ v) := by rw [real_inner_comm, hq3]
  have hcap := cellPt_cap hv0 (hF0 w hwF) (hθ v hv) (hθ w hwF) (hang v hv w hwF hwv) hqn hvq
  rw [hw'eq, ← hgdef] at hcap
  have hx := hXc w' hw'
  have hy' := hYs w' hw'
  have e1 : inner ℝ (w' - g) q = sin (θ v) * B w' + cos (θ v) * inner ℝ (w' - g) u := by
    rw [hA.inner_eq (w' - g) q, hq1, hq2, hq3, hx, hy']
    linear_combination (sin (θ v) * B w') * hcs w' hw'
  have h1 : sin (θ v) * B w' + cos (θ v) * inner ℝ (w' - g) u ≤ 0 := by
    rw [← e1, inner_sub_left]; linarith
  have e2 : inner ℝ (w' - g) y = B w' * (c w' * inner ℝ y a1 + s w' * inner ℝ y a2) +
      inner ℝ (w' - g) u * inner ℝ y u := by
    rw [hA.inner_eq (w' - g) y, hx, hy']; ring
  have hTw := hT w' hw'
  have hneg : inner ℝ (w' - g) y < 0 := by
    rw [e2]
    have k1 := mul_lt_mul_of_pos_left hTw hbpos
    have k2 : (sin (θ v) * B w' + cos (θ v) * inner ℝ (w' - g) u) * inner ℝ y u ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 hZ.le
    have k3 : cos (θ v) * (B w' * (c w' * inner ℝ y a1 + s w' * inner ℝ y a2) +
        inner ℝ (w' - g) u * inner ℝ y u) < 0 := by linarith
    by_contra hcon
    have := mul_nonneg hC.le (not_lt.1 hcon)
    linarith
  rw [inner_sub_left] at hneg
  linarith

/-- The estimate on the cells of the points of a saturated packing. -/
theorem cellBound : CellBound := by
  intro F θ hF0 hθ hang hpos
  classical
  have hsys := cellSys_of hF0 hθ hang hpos
  have hinj := cellPt_inj hF0 hθ hang
  refine ⟨fun v => (nbrs (F.image (cellPt θ)) (cellPt θ v)).card,
    fun v hv => three_le_nbrs hsys (Finset.mem_image_of_mem _ hv), ?_, ?_⟩
  · have h1 := sum_nbrs_le hsys
    rw [Finset.sum_image hinj, Finset.card_image_of_injOn (fun x hx y hy e => hinj x hx y hy e)]
      at h1
    exact h1
  · calc ∑ v ∈ F, max 0 (regArea (cos (θ v))
          ((nbrs (F.image (cellPt θ)) (cellPt θ v)).card : ℝ))
        ≤ ∑ v ∈ F, 3 * mu (cell (F.image (cellPt θ)) (cellPt θ v)) :=
          Finset.sum_le_sum fun v hv => max_le (mul_nonneg (by norm_num) (mu_nonneg _))
            (cell_area_bound hF0 hθ hang hsys hv)
      _ = 3 * ∑ a ∈ F.image (cellPt θ), mu (cell (F.image (cellPt θ)) a) := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ 4 * π := by
          have := sum_mu_cell_le (F.image (cellPt θ))
          linarith

/-- Flyspeck's `FCDJDOT`: the existence of a contravening packing, if `scriptL V > 12` for some
packing in the annulus. -/
theorem fcdjdot : FCDJDOT_concl := fcdjdot_of_cellBound cellBound

/-- The Kepler conjecture, from the nonlinear inequalities, the classification of tame graphs,
and the conclusion of the packing chapter (which is not proved yet). -/
theorem kepler_conjecture_of_packing (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification) (hpack : PackingChapterMainConclusion) :
    KeplerConjecture :=
  kepler_conjecture_of_parts h hclass hpack fcdjdot

end Kepler.Sample
