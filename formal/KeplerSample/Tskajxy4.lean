/-
The first half of the main statement, stage 21: `gammaX` of a 4-cell (`packing/TSKAJXY1.hl`,
`gammaX_gamm4fgcy`).

* `triple_ne_of_not_null`: four points with a convex hull that is not null are not in a plane;
* `dihX_hull_y`: the angle `dihX` of a cell that is a tetrahedron, as `dih_y` of the distances;
* `gammaX_four_cell`: for a 4-cell `X` of `[u0, u1, u2, u3]` that is not null,
  `gammaX V X lmfun = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun` with the six distances, and
  `hl [u0, u1, u2, u3] < √2`.
-/
import KeplerSample.TetraSol

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

local macro "perm4" : tactic =>
  `(tactic| (ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

theorem triple_ne_of_not_null {u v A B : Space}
    (hn : ¬ NullSet (convexHull ℝ ({u, v, A, B} : Set Space))) :
    triple (v - u) (A - u) (B - u) ≠ 0 := by
  intro h
  apply hn
  have hv := vol_tetra u v A B
  rw [h, abs_zero, zero_div] at hv
  have hfin : volume (convexHull ℝ ({u, v, A, B} : Set Space)) ≠ ⊤ :=
    ((Set.toFinite ({u, v, A, B} : Set Space)).isCompact_convexHull ℝ).measure_lt_top.ne
  unfold vol at hv
  rcases (ENNReal.toReal_eq_zero_iff _).1 hv with h0 | h0
  · exact h0
  · exact absurd h0 hfin

theorem ne_of_triple_sub {u v a b : Space} (h : triple (v - u) a b ≠ 0) : u ≠ v := by
  rintro rfl
  exact h (by tr)

/-- The angle `dihX` of a cell that is a tetrahedron. -/
theorem dihX_hull_y {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V)
    (hn : ¬ NullSet X) {u v A B : Space} (hu : u ∈ V) (hv : v ∈ V) (huX : u ∈ X) (hvX : v ∈ X)
    (hXe : X = convexHull ℝ ({u, v, A, B} : Set Space)) :
    dihX V X u v = Flyspeck.dih_y (dist u v) (dist u A) (dist u B) (dist A B) (dist v B)
      (dist v A) := by
  have hD : triple (v - u) (A - u) (B - u) ≠ 0 := triple_ne_of_not_null (by rw [← hXe]; exact hn)
  have huv := ne_of_triple_sub hD
  obtain ⟨ε1, h1, e1⟩ := dihX_vol hP hX hn hu hv huX hvX huv
  obtain ⟨ε2, h2, e2⟩ := hull_eq_wedge_near hD
  have hε : 0 < min ε1 ε2 := lt_min h1 h2
  have heq : X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) (min ε1 ε2) =
      affGe {u, v} {A, B} ∩ ball (u + (1 / 2 : ℝ) • (v - u)) (min ε1 ε2) := by
    ext x
    constructor
    · rintro ⟨hx, hb⟩
      have h3 : x ∈ convexHull ℝ ({u, v, A, B} : Set Space) ∩
          ball (u + (1 / 2 : ℝ) • (v - u)) ε2 :=
        ⟨hXe ▸ hx, ball_subset_ball (min_le_right _ _) hb⟩
      rw [e2] at h3
      exact ⟨h3.1, hb⟩
    · rintro ⟨hx, hb⟩
      have h3 : x ∈ affGe {u, v} {A, B} ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε2 :=
        ⟨hx, ball_subset_ball (min_le_right _ _) hb⟩
      rw [← e2] at h3
      exact ⟨hXe ▸ h3.1, hb⟩
  have a1 := e1 _ hε (min_le_left _ _)
  have a2 := vol_wedge hD (1 / 2) hε
  rw [heq, a2] at a1
  have h3 : 0 < min ε1 ε2 ^ 3 := pow_pos hε 3
  have h4 := mul_right_cancel₀ h3.ne' a1
  rw [← dihV_dih_y hD]
  linarith

set_option maxHeartbeats 3200000 in
/-- `gammaX_gamm4fgcy`: `gammaX` of a 4-cell. -/
theorem gammaX_four_cell {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (hn : ¬ NullSet (mcell 4 V [u0, u1, u2, u3])) :
    gammaX V (mcell 4 V [u0, u1, u2, u3]) lmfun =
      Flyspeck.gamma4fgcy (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3) (dist u1 u3)
        (dist u1 u2) lmfun ∧ hl [u0, u1, u2, u3] < √2 := by
  have hne : (mcell 4 V [u0, u1, u2, u3]).Nonempty := by
    by_contra h
    exact hn (by rw [NullSet, not_nonempty_iff_eq_empty.1 h]; exact measure_empty)
  have hm4 : mcell 4 V [u0, u1, u2, u3] = mcell4 V [u0, u1, u2, u3] := by simp [mcell]
  have hc : hl [u0, u1, u2, u3] < √2 := by
    by_contra hc
    obtain ⟨x, hx⟩ := hne
    rw [hm4] at hx
    unfold mcell4 at hx
    rw [if_neg hc] at hx
    exact hx
  refine ⟨?_, hc⟩
  have hVi : ∀ w ∈ [u0, u1, u2, u3], w ∈ V ∧ w ∈ mcell 4 V [u0, u1, u2, u3] := fun w hw =>
    ⟨hb.subset hw, take_mem_mcell hP hb (by norm_num) le_rfl hne (by simpa using hw)⟩
  obtain ⟨X, hXd⟩ : ∃ X, X = mcell 4 V [u0, u1, u2, u3] := ⟨_, rfl⟩
  rw [← hXd] at hn hVi ⊢
  have hXe : X = convexHull ℝ ({u0, u1, u2, u3} : Set Space) := by
    rw [hXd, hm4]
    unfold mcell4
    rw [if_pos hc]
    congr 1
    ext v
    simp
  have hXm : X ∈ mcellSet V := ⟨4, _, hXd, hb⟩
  have hVX : VX V X = ↑([u0, u1, u2, u3].toFinset) := by
    rw [VX_eq hP hXm hn]
    ext w
    rw [Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨hwV, hwX⟩
      rw [hXd] at hwX
      have := (mem_V_mcell hP hb le_rfl hwV hwX).2
      simpa using this
    · intro hw
      exact hVi w hw
  have hnH : ∀ {u v A B : Space}, ({u, v, A, B} : Set Space) = {u0, u1, u2, u3} →
      triple (v - u) (A - u) (B - u) ≠ 0 := fun h =>
    triple_ne_of_not_null (by rw [h, ← hXe]; exact hn)
  have hXr : ∀ {u v A B : Space}, ({u, v, A, B} : Set Space) = {u0, u1, u2, u3} →
      X = convexHull ℝ ({u, v, A, B} : Set Space) := fun h => by rw [h]; exact hXe
  -- the orders of the four points
  have s1 : ({u1, u0, u3, u2} : Set Space) = {u0, u1, u2, u3} := by perm4
  have s2 : ({u3, u2, u1, u0} : Set Space) = {u0, u1, u2, u3} := by perm4
  have s3 : ({u2, u3, u0, u1} : Set Space) = {u0, u1, u2, u3} := by perm4
  have d2 : ({u0, u2, u3, u1} : Set Space) = {u0, u1, u2, u3} := by perm4
  have d3 : ({u0, u3, u1, u2} : Set Space) = {u0, u1, u2, u3} := by perm4
  have d4 : ({u3, u2, u0, u1} : Set Space) = {u0, u1, u2, u3} := by perm4
  have d5 : ({u1, u3, u0, u2} : Set Space) = {u0, u1, u2, u3} := by perm4
  have d6 : ({u1, u2, u0, u3} : Set Space) = {u0, u1, u2, u3} := by perm4
  have h01 : u0 ≠ u1 := ne_of_triple_sub (hnH rfl)
  have h02 : u0 ≠ u2 := ne_of_triple_sub (hnH d2)
  have h03 : u0 ≠ u3 := ne_of_triple_sub (hnH d3)
  have h32 : u3 ≠ u2 := ne_of_triple_sub (hnH d4)
  have h13 : u1 ≠ u3 := ne_of_triple_sub (hnH d5)
  have h12 : u1 ≠ u2 := ne_of_triple_sub (hnH d6)
  have hnd : [u0, u1, u2, u3].Nodup := by
    simp [h01, h02, h03, h12, h13, h32.symm]
  -- the solid angles
  have S0 : sol u0 X = Flyspeck.sol_y (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
      (dist u1 u3) (dist u1 u2) := by
    rw [hXe]
    exact sol_tetra_y (hnH rfl)
  have S1 : sol u1 X = Flyspeck.sol_y (dist u1 u0) (dist u1 u3) (dist u1 u2) (dist u3 u2)
      (dist u0 u2) (dist u0 u3) := by
    rw [hXr s1]
    exact sol_tetra_y (hnH s1)
  have S3 : sol u3 X = Flyspeck.sol_y (dist u3 u2) (dist u3 u1) (dist u3 u0) (dist u1 u0)
      (dist u2 u0) (dist u2 u1) := by
    rw [hXr s2]
    exact sol_tetra_y (hnH s2)
  have S2 : sol u2 X = Flyspeck.sol_y (dist u2 u3) (dist u2 u0) (dist u2 u1) (dist u0 u1)
      (dist u3 u1) (dist u3 u0) := by
    rw [hXr s3]
    exact sol_tetra_y (hnH s3)
  have hsolid : totalSolid V X = sol u0 X + sol u1 X + sol u2 X + sol u3 X := by
    unfold totalSolid
    rw [hVX, finsum_mem_coe_finset, List.sum_toFinset _ hnd]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  -- the edges
  have hmemVX : ∀ w ∈ [u0, u1, u2, u3], w ∈ VX V X := fun w hw => by
    rw [hVX]
    exact Finset.mem_coe.2 (List.mem_toFinset.2 hw)
  have tdiag : ∀ w, tX V X w w = 0 := fun w => by
    unfold tX
    rw [if_neg]
    intro h
    exact (mem_edgeX_iff.1 h).2.2 rfl
  have tval : ∀ {u v A B : Space}, ({u, v, A, B} : Set Space) = {u0, u1, u2, u3} →
      tX V X u v = Flyspeck.dih_y (dist u v) (dist u A) (dist u B) (dist A B) (dist v B)
        (dist v A) * lmfun (dist u v / 2) := by
    intro u v A B h
    have huv : u ≠ v := ne_of_triple_sub (hnH h)
    have hu : u ∈ [u0, u1, u2, u3] := by
      have : u ∈ ({u0, u1, u2, u3} : Set Space) := by rw [← h]; simp
      simpa using this
    have hv : v ∈ [u0, u1, u2, u3] := by
      have : v ∈ ({u0, u1, u2, u3} : Set Space) := by rw [← h]; simp
      simpa using this
    unfold tX
    rw [if_pos (mem_edgeX_iff.2 ⟨hmemVX u hu, hmemVX v hv, huv⟩), hl_pair,
      dihX_hull_y hP hXm hn (hVi u hu).1 (hVi v hv).1 (hVi u hu).2 (hVi v hv).2 (hXr h)]
  have hedge : edgeSum V X lmfun = tX V X u0 u1 + tX V X u0 u2 + tX V X u0 u3 +
      tX V X u3 u2 + tX V X u1 u3 + tX V X u1 u2 := by
    rw [edgeSum_eq hP hXm [u0, u1, u2, u3].toFinset hVX.subset]
    simp only [List.sum_toFinset _ hnd, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [tdiag u0, tdiag u1, tdiag u2, tdiag u3, tX_symm hP hXm u1 u0, tX_symm hP hXm u2 u0,
      tX_symm hP hXm u3 u0, tX_symm hP hXm u2 u1, tX_symm hP hXm u3 u1, tX_symm hP hXm u2 u3]
    ring
  have hvol : vol X = Flyspeck.vol_y (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
      (dist u1 u3) (dist u1 u2) := by
    rw [hXe]
    exact vol_tetra_y u0 u1 u2 u3
  unfold gammaX
  rw [hsolid, hedge, hvol, S0, S1, S2, S3, tval rfl, tval d2, tval d3, tval d4, tval d5,
    tval d6]
  unfold Flyspeck.gamma4fgcy Flyspeck.gamma4f Flyspeck.vol4f
  simp only [dist_comm u1 u0, dist_comm u2 u0, dist_comm u3 u0, dist_comm u2 u1,
    dist_comm u3 u1, dist_comm u3 u2]
  ring

end Kepler.Sample
