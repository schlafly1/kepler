/-
Sample port: a quadrilateral is two triangles (`local/terminal.hl`, `vv_split_azim`,
`vv_quad_split012`, `vv_quad_split123`, `terminal_quad_lemma`).

* `node_split`: at a node `vv i` of a convex local fan of a sequence, the angle is the sum of
  the angles on the two sides of another node `vv j`.
* `quad_split_02`, `quad_split_13`: for a sequence of period 4 that is a convex local fan,
  `tauFun` is `tau3 + tau3` of the two triangles on a diagonal that is not on a line through
  the origin.
* `quad_arrow`: an unadorned system of quadrilaterals has no minimizer if `tauFun` is at least
  its constant on its configurations.
-/
import KeplerSample.QuadTerminal

namespace Kepler.Sample
open Set Function Real

theorem rhoFun_eq (y : ℝ) : rhoFun y = Flyspeck.rho y := by
  have hc : Flyspeck.const1 = sol0 / π := by
    rw [Flyspeck.Derive.const1_eq]
    unfold FS.const1 FS.sol0 sol0
    ring
  unfold rhoFun Flyspeck.rho Flyspeck.ly Flyspeck.interp h0
  rw [hc]
  have := pi_pos.ne'
  field_simp
  ring

section seq
variable {vv : ℕ → Space} {k : ℕ}

/-- `vv_split_azim`, for `dihV`. -/
theorem node_split (hk : 3 ≤ k) (hper : periodic vv k)
    (hinj : ∀ i j, vv i = vv j → i % k = j % k)
    (hc : convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv)) (i j : ℕ)
    (hz : ¬ Collinear ℝ {0, vv i, vv j}) :
    dihV 0 (vv i) (vv (i + 1)) (vv (i + (k - 1))) =
      dihV 0 (vv i) (vv (i + 1)) (vv j) + dihV 0 (vv i) (vv j) (vv (i + (k - 1))) := by
  have hfan : FAN 0 (Scs.nodes vv) (Scs.edges vv) := hc.1.1
  obtain ⟨n1, n2⟩ := seq_not_collinear hk hper hinj hfan i
  have hE := EE_eq hk hper hinj i
  have hne := next_ne hk hinj i
  have T1 : 0 ≤ triple (vv i) (vv (i + 1)) (vv (i + (k - 1))) :=
    triple_nonneg_seq hk hper hinj hc i (i + (k - 1))
  have T2 : 0 ≤ triple (vv i) (vv (i + 1)) (vv j) := triple_nonneg_seq hk hper hinj hc i j
  have T3 : 0 ≤ triple (vv i) (vv j) (vv (i + (k - 1))) := by
    have := triple_nonneg_seq hk hper hinj hc (i + (k - 1)) j
    rw [show i + (k - 1) + 1 = i + k by omega, hper i, triple_rot] at this
    exact this
  have A := azim_le_pi_of_triple n1 hz T2
  have B := azim_le_pi_of_triple n1 n2 T1
  have C := azim_le_pi_of_triple hz n2 T3
  have C0 := azim_nonneg 0 (vv i) (vv j) (vv (i + (k - 1)))
  have B0 := azim_nonneg 0 (vv i) (vv (i + 1)) (vv (i + (k - 1)))
  rw [← azim_eq_dihV n1 n2 B, ← azim_eq_dihV n1 hz A, ← azim_eq_dihV hz n2 C]
  rcases azim_add n1 hz n2 with e | e
  · exact e.symm
  · exfalso
    have Bz : azim 0 (vv i) (vv (i + 1)) (vv (i + (k - 1))) = 0 := by
      have := pi_pos
      linarith
    have hw : vv (i + 1) ∈ EE (vv i) (Scs.edges vv) := by
      rw [hE]
      exact mem_insert _ _
    have hw' : vv (i + (k - 1)) ∈ EE (vv i) (Scs.edges vv) := by
      rw [hE]
      exact mem_insert_of_mem _ rfl
    exact hne ((fan_cyclicAt hfan (vv i)).2.2 _ hw _ hw' Bz)

end seq

section quad
variable {vv : ℕ → Space}

theorem tauFun_quad (hper : periodic vv 4) (hinj : ∀ i j, vv i = vv j → i % 4 = j % 4)
    (hc : convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv)) :
    tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) =
      Flyspeck.rho ‖vv 0‖ * dihV 0 (vv 0) (vv 1) (vv 3) +
        Flyspeck.rho ‖vv 1‖ * dihV 0 (vv 1) (vv 2) (vv 0) +
        Flyspeck.rho ‖vv 2‖ * dihV 0 (vv 2) (vv 3) (vv 1) +
        Flyspeck.rho ‖vv 3‖ * dihV 0 (vv 3) (vv 0) (vv 2) - (π + sol0) * 2 := by
  have p4 : vv 4 = vv 0 := hper 0
  have p5 : vv 5 = vv 1 := hper 1
  have p6 : vv 6 = vv 2 := hper 2
  rw [tauFun_eq (k := 4) (by norm_num) hper hinj hc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rhoFun_eq]
  norm_num
  rw [p4, p5, p6]

/-- `vv_quad_split012`. -/
theorem quad_split_02 (hper : periodic vv 4) (hinj : ∀ i j, vv i = vv j → i % 4 = j % 4)
    (hc : convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv))
    (hz : ¬ Collinear ℝ {0, vv 0, vv 2}) :
    tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) =
      tau3 (vv 0) (vv 1) (vv 2) + tau3 (vv 2) (vv 3) (vv 0) := by
  have p5 : vv 5 = vv 1 := hper 1
  have hz' : ¬ Collinear ℝ {0, vv 2, vv 0} := by rw [pair_comm]; exact hz
  have N0 : dihV 0 (vv 0) (vv 1) (vv 3) =
      dihV 0 (vv 0) (vv 1) (vv 2) + dihV 0 (vv 0) (vv 2) (vv 3) :=
    node_split (k := 4) (by norm_num) hper hinj hc 0 2 hz
  have N2 : dihV 0 (vv 2) (vv 3) (vv 5) =
      dihV 0 (vv 2) (vv 3) (vv 0) + dihV 0 (vv 2) (vv 0) (vv 5) :=
    node_split (k := 4) (by norm_num) hper hinj hc 2 0 hz'
  rw [p5] at N2
  rw [tauFun_quad hper hinj hc, N0, N2]
  unfold tau3
  ring

/-- `vv_quad_split123`. -/
theorem quad_split_13 (hper : periodic vv 4) (hinj : ∀ i j, vv i = vv j → i % 4 = j % 4)
    (hc : convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv))
    (hz : ¬ Collinear ℝ {0, vv 1, vv 3}) :
    tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) =
      tau3 (vv 1) (vv 2) (vv 3) + tau3 (vv 3) (vv 0) (vv 1) := by
  have p4 : vv 4 = vv 0 := hper 0
  have p6 : vv 6 = vv 2 := hper 2
  have hz' : ¬ Collinear ℝ {0, vv 3, vv 1} := by rw [pair_comm]; exact hz
  have N1 : dihV 0 (vv 1) (vv 2) (vv 4) =
      dihV 0 (vv 1) (vv 2) (vv 3) + dihV 0 (vv 1) (vv 3) (vv 4) :=
    node_split (k := 4) (by norm_num) hper hinj hc 1 3 hz
  have N3 : dihV 0 (vv 3) (vv 4) (vv 6) =
      dihV 0 (vv 3) (vv 4) (vv 1) + dihV 0 (vv 3) (vv 1) (vv 6) :=
    node_split (k := 4) (by norm_num) hper hinj hc 3 1 hz'
  rw [p4] at N1
  rw [p4, p6] at N3
  rw [tauFun_quad hper hinj hc, N1, N3]
  unfold tau3
  ring

/-- `terminal_quad_lemma`: an unadorned system of quadrilaterals has no minimizer if `tauFun`
is at least its constant. -/
theorem quad_arrow {d : ℝ} {a b : ℕ → ℕ → ℝ} (hpos : ∀ i j, i % 4 ≠ j % 4 → 0 < a i j)
    (H : ∀ vv : ℕ → Space, Scs.nodes vv ⊆ ballAnnulus → periodic vv 4 →
      (∀ i j, a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ b i j) →
      (∀ i j, vv i = vv j → i % 4 = j % 4) →
      convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) →
      d ≤ tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv)) :
    scsArrow {mkUnadorned 4 d a b} ∅ := by
  refine ⟨fun s hs => absurd hs (by simp), Or.inl ?_⟩
  intro s hs
  rw [mem_singleton_iff] at hs
  subst hs
  apply subset_empty_iff.1
  rintro vv ⟨⟨⟨hB, -, hneg⟩, -⟩, -⟩
  exfalso
  rw [taustar_unadorned (by norm_num)] at hneg
  have := H vv hB.1 hB.2.1 hB.2.2.1 (BBs_inj hpos hB) (BBs_convex (by norm_num) hB)
  linarith

end quad

end Kepler.Sample
