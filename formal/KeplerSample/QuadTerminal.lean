/-
Sample port: the terminal quadrilateral `scs_4T1` of `OCBICBY` (`local/terminal.hl`,
`empty_4T1`).

* `delta_four`: the polynomial `delta_x` of the six squared distances of four points is not
  negative (`DELTA_Y_POS_4POINTS`).
* `csAdj4`: the values of `cs_adj 4` (`cs_adj4_EXPLICIT`).
* `empty_4T1 : scsArrow {scs_4T1} ∅`.  The system has no configurations: four points with the
  four sides `2` and the two diagonals at least `3` have `delta_x < 0`.  No nonlinear inequality
  is used.
-/
import KeplerSample.TriTerminal

namespace Kepler.Sample
open Set Function Real

/-- `DELTA_Y_POS_4POINTS`. -/
theorem delta_four (v0 v1 v2 v3 : Space) :
    0 ≤ FS.delta_x (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2) (dist v2 v3 ^ 2)
      (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
  have h := delta_x_triple (v1 - v0) (v2 - v0) (v3 - v0)
  rw [dist_sub_right, dist_sub_right, dist_sub_right, ← dist_eq_norm, ← dist_eq_norm,
    ← dist_eq_norm, dist_comm v1 v0, dist_comm v2 v0, dist_comm v3 v0] at h
  rw [h]
  positivity

/-- `cs_adj4_EXPLICIT`. -/
theorem csAdj4 (a1 a2 : ℝ) :
    csAdj 4 a1 a2 0 1 = a1 ∧ csAdj 4 a1 a2 1 2 = a1 ∧ csAdj 4 a1 a2 2 3 = a1 ∧
      csAdj 4 a1 a2 0 3 = a1 ∧ csAdj 4 a1 a2 0 2 = a2 ∧ csAdj 4 a1 a2 1 3 = a2 := by
  simp [csAdj]

/-- `empty_4T1`: the system `scs_4T1` has no configurations. -/
theorem empty_4T1 : scsArrow {scs_4T1} ∅ := by
  refine ⟨fun s hs => absurd hs (by simp), Or.inl ?_⟩
  intro s hs
  rw [mem_singleton_iff] at hs
  subst hs
  apply subset_empty_iff.1
  rintro vv ⟨⟨⟨hB, -, -⟩, -⟩, -⟩
  exfalso
  obtain ⟨-, -, hbnd, -⟩ := hB
  have hb : ∀ i j, csAdj 4 2 3 i j ≤ dist (vv i) (vv j) ∧
      dist (vv i) (vv j) ≤ csAdj 4 2 6 i j := hbnd
  obtain ⟨a01, a12, a23, a03, a02, a13⟩ := csAdj4 2 3
  obtain ⟨b01, b12, b23, b03, -, -⟩ := csAdj4 2 6
  have h01 := hb 0 1
  have h12 := hb 1 2
  have h23 := hb 2 3
  have h03 := hb 0 3
  have h02 := (hb 0 2).1
  have h13 := (hb 1 3).1
  rw [a01, b01] at h01
  rw [a12, b12] at h12
  rw [a23, b23] at h23
  rw [a03, b03] at h03
  rw [a02] at h02
  rw [a13] at h13
  have d01 : dist (vv 0) (vv 1) = 2 := le_antisymm h01.2 h01.1
  have d12 : dist (vv 1) (vv 2) = 2 := le_antisymm h12.2 h12.1
  have d23 : dist (vv 2) (vv 3) = 2 := le_antisymm h23.2 h23.1
  have d03 : dist (vv 0) (vv 3) = 2 := le_antisymm h03.2 h03.1
  have h := delta_four (vv 0) (vv 1) (vv 2) (vv 3)
  rw [d01, d03, d23, d12] at h
  generalize dist (vv 0) (vv 2) = z at h h02
  generalize dist (vv 1) (vv 3) = y at h h13
  have e : FS.delta_x (2 ^ 2) (z ^ 2) (2 ^ 2) (2 ^ 2) (y ^ 2) (2 ^ 2) =
      -(y ^ 2 * z ^ 2 * (y ^ 2 + z ^ 2 - 16)) := by
    unfold FS.delta_x
    ring
  rw [e] at h
  have hy : 9 ≤ y ^ 2 := by nlinarith
  have hz : 9 ≤ z ^ 2 := by nlinarith
  have := mul_pos (mul_pos (show 0 < y ^ 2 by linarith) (show 0 < z ^ 2 by linarith))
    (show 0 < y ^ 2 + z ^ 2 - 16 by linarith)
  linarith

end Kepler.Sample
