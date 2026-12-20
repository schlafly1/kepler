/-
The first half of the main statement, stage 23: `gammaX` of a 3-cell (`packing/TSKAJXY1.hl`,
`gammaX_gamma3f`).

A 3-cell of `[u0, u1, u2, u3]` is the convex hull of `u0`, `u1`, `u2` and of the point `mxi`,
which is at the distance `√2` from the three points.

* `gammaX_three_cell`: for a 3-cell `X` that is not null,
  `gammaX V X lmfun = gamma3f y4 y5 y6 sqrt2 lmfun` with `y4 = dist u1 u2`, `y5 = dist u0 u2`,
  `y6 = dist u0 u1`, and `hl [u0, u1, u2] < √2 ≤ hl [u0, u1, u2, u3]`, and `0 < Δ` for the
  simplex of the cell.
-/
import KeplerSample.Tskajxy4b

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

local macro "perm4" : tactic =>
  `(tactic| (ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto))

theorem sqrt2_fly : Flyspeck.sqrt2 = √2 := by
  unfold Flyspeck.sqrt2
  exact Flyspeck.Derive.hsqrt_of_nonneg (by norm_num)

set_option maxHeartbeats 3200000 in
/-- `gammaX_gamma3f`: `gammaX` of a 3-cell. -/
theorem gammaX_three_cell {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (hn : ¬ NullSet (mcell 3 V [u0, u1, u2, u3])) :
    gammaX V (mcell 3 V [u0, u1, u2, u3]) lmfun =
      Flyspeck.gamma3f (dist u1 u2) (dist u0 u2) (dist u0 u1) Flyspeck.sqrt2 lmfun ∧
      hl [u0, u1, u2] < √2 ∧ √2 ≤ hl [u0, u1, u2, u3] ∧
      0 < FS.delta_x 2 2 2 (dist u1 u2 * dist u1 u2) (dist u0 u2 * dist u0 u2)
        (dist u0 u1 * dist u0 u1) ∧ u0 ≠ u2 ∧ u1 ≠ u0 ∧ u2 ≠ u1 := by
  have hne : (mcell 3 V [u0, u1, u2, u3]).Nonempty := by
    by_contra h
    exact hn (by rw [NullSet, not_nonempty_iff_eq_empty.1 h]; exact measure_empty)
  have hm3 : mcell 3 V [u0, u1, u2, u3] = mcell3 V [u0, u1, u2, u3] := by simp [mcell]
  have hc : hl [u0, u1, u2] < √2 ∧ √2 ≤ hl [u0, u1, u2, u3] := by
    by_contra hc
    obtain ⟨x, hx⟩ := hne
    rw [hm3, mcell3_explicit, if_neg hc] at hx
    exact hx
  obtain ⟨f0, f1, f2, -, -⟩ := mxi_facts hP hb hc.1 hc.2
  obtain ⟨s, hs⟩ : ∃ s, s = mxi V [u0, u1, u2, u3] := ⟨_, rfl⟩
  rw [← hs] at f0 f1 f2
  have hVi : ∀ w ∈ [u0, u1, u2], w ∈ V ∧ w ∈ mcell 3 V [u0, u1, u2, u3] := fun w hw =>
    ⟨hb.subset (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto),
      take_mem_mcell hP hb (by norm_num) (by norm_num) hne (by simpa using hw)⟩
  obtain ⟨X, hXd⟩ : ∃ X, X = mcell 3 V [u0, u1, u2, u3] := ⟨_, rfl⟩
  rw [← hXd] at hn hVi ⊢
  have hXe : X = convexHull ℝ ({s, u0, u1, u2} : Set Space) := by
    rw [hXd, hm3, mcell3_explicit, if_pos hc, ← hs]
    congr 1
    ext v
    simp only [mem_union, mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
      mem_singleton_iff, mem_insert_iff]
    tauto
  have hXm : X ∈ mcellSet V := ⟨3, _, hXd, hb⟩
  have hVX : VX V X = ↑([u0, u1, u2].toFinset) := by
    rw [VX_eq hP hXm hn]
    ext w
    rw [Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨hwV, hwX⟩
      rw [hXd] at hwX
      have := (mem_V_mcell hP hb (by norm_num : 3 ≤ 4) hwV hwX).2
      simpa using this
    · intro hw
      exact hVi w hw
  have hnH : ∀ {u v A B : Space}, ({u, v, A, B} : Set Space) = {s, u0, u1, u2} →
      triple (v - u) (A - u) (B - u) ≠ 0 := fun h =>
    triple_ne_of_not_null (by rw [h, ← hXe]; exact hn)
  have hXr : ∀ {u v A B : Space}, ({u, v, A, B} : Set Space) = {s, u0, u1, u2} →
      X = convexHull ℝ ({u, v, A, B} : Set Space) := fun h => by rw [h]; exact hXe
  have p0 : ({u0, u2, u1, s} : Set Space) = {s, u0, u1, u2} := by perm4
  have p1 : ({u1, u0, u2, s} : Set Space) = {s, u0, u1, u2} := by perm4
  have p2 : ({u2, u1, u0, s} : Set Space) = {s, u0, u1, u2} := by perm4
  have h02 : u0 ≠ u2 := ne_of_triple_sub (hnH p0)
  have h10 : u1 ≠ u0 := ne_of_triple_sub (hnH p1)
  have h21 : u2 ≠ u1 := ne_of_triple_sub (hnH p2)
  have hnd : [u0, u1, u2].Nodup := by
    simp [h10.symm, h02, h21.symm]
  -- the solid angles
  have S0 : sol u0 X = Flyspeck.sol_y (dist u0 u2) (dist u0 u1) (dist u0 s) (dist u1 s)
      (dist u2 s) (dist u2 u1) := by
    rw [hXr p0]
    exact sol_tetra_y (hnH p0)
  have S1 : sol u1 X = Flyspeck.sol_y (dist u1 u0) (dist u1 u2) (dist u1 s) (dist u2 s)
      (dist u0 s) (dist u0 u2) := by
    rw [hXr p1]
    exact sol_tetra_y (hnH p1)
  have S2 : sol u2 X = Flyspeck.sol_y (dist u2 u1) (dist u2 u0) (dist u2 s) (dist u0 s)
      (dist u1 s) (dist u1 u0) := by
    rw [hXr p2]
    exact sol_tetra_y (hnH p2)
  have hsolid : totalSolid V X = sol u0 X + sol u1 X + sol u2 X := by
    unfold totalSolid
    rw [hVX, finsum_mem_coe_finset, List.sum_toFinset _ hnd]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  -- the edges
  have hmemVX : ∀ w ∈ [u0, u1, u2], w ∈ VX V X := fun w hw => by
    rw [hVX]
    exact Finset.mem_coe.2 (List.mem_toFinset.2 hw)
  have tdiag : ∀ w, tX V X w w = 0 := fun w => by
    unfold tX
    rw [if_neg]
    intro h
    exact (mem_edgeX_iff.1 h).2.2 rfl
  have tval : ∀ {u v A B : Space}, u ∈ [u0, u1, u2] → v ∈ [u0, u1, u2] →
      ({u, v, A, B} : Set Space) = {s, u0, u1, u2} →
      tX V X u v = Flyspeck.dih_y (dist u v) (dist u A) (dist u B) (dist A B) (dist v B)
        (dist v A) * lmfun (dist u v / 2) := by
    intro u v A B hu hv h
    have huv : u ≠ v := ne_of_triple_sub (hnH h)
    unfold tX
    rw [if_pos (mem_edgeX_iff.2 ⟨hmemVX u hu, hmemVX v hv, huv⟩), hl_pair,
      dihX_hull_y hP hXm hn (hVi u hu).1 (hVi v hv).1 (hVi u hu).2 (hVi v hv).2 (hXr h)]
  have hedge : edgeSum V X lmfun = tX V X u2 u1 + tX V X u0 u2 + tX V X u1 u0 := by
    rw [edgeSum_eq hP hXm [u0, u1, u2].toFinset hVX.subset]
    simp only [List.sum_toFinset _ hnd, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [tdiag u0, tdiag u1, tdiag u2, tX_symm hP hXm u0 u1, tX_symm hP hXm u2 u0,
      tX_symm hP hXm u1 u2]
    ring
  have hvol : vol X = Flyspeck.vol_y (dist s u0) (dist s u1) (dist s u2) (dist u1 u2)
      (dist u0 u2) (dist u0 u1) := by
    rw [hXe]
    exact vol_tetra_y s u0 u1 u2
  have hΔ : 0 < FS.delta_x 2 2 2 (dist u1 u2 * dist u1 u2) (dist u0 u2 * dist u0 u2)
      (dist u0 u1 * dist u0 u1) := by
    have e := delta_x_triple (u0 - s) (u1 - s) (u2 - s)
    rw [dist_sub_right, dist_sub_right, dist_sub_right, ← dist_eq_norm, ← dist_eq_norm,
      ← dist_eq_norm, dist_comm u0 s, dist_comm u1 s, dist_comm u2 s, f0, f1, f2,
      sq_sqrt (by norm_num), sq (dist u1 u2), sq (dist u0 u2), sq (dist u0 u1)] at e
    rw [e]
    have hne := hnH (u := s) (v := u0) (A := u1) (B := u2) rfl
    have := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
    linarith
  refine ⟨?_, hc.1, hc.2, hΔ, h02, h10, h21⟩
  unfold gammaX
  rw [hsolid, hedge, hvol, S0, S1, S2, tval (by simp) (by simp) p2, tval (by simp) (by simp) p0,
    tval (by simp) (by simp) p1]
  unfold Flyspeck.gamma3f Flyspeck.vol3r Flyspeck.vol3f
  simp only [dist_comm u0 s, dist_comm u1 s, dist_comm u2 s, f0, f1, f2, sqrt2_fly,
    dist_comm u2 u1, dist_comm u1 u0, dist_comm u2 u0]
  ring

end Kepler.Sample
