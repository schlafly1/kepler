/-
Sample port: the terminal pentagon `scs_5T1` of `OCBICBY` (`local/OCBICBY.hl`, `dih_y_mono`,
`empty_5T1`; `local/VPWSHTO.hl`, `VPWSHTO_PRIME`), from the nonlinear inequalities
`main_nonlinear_terminal_v11`.

The pentagon has five sides `2` and the diagonals at least `3.01`.

* `pent_diag`: a pentagon with sides `2` has a node with two diagonals at most `1 + √5`
  (`VPWSHTO`).  This is Ptolemy's inequality for the five sets of four nodes (`cyc5`), with no
  hypothesis on the position of the nodes.
* `dih_y_mono`: `dih_y` does not decrease in the opposite edge.
* `nodes_shift`, `edges_shift`, `darts_shift`: a rotation of the sequence does not change the fan.
* `tauFun_pent`, `pent_core`: with the two diagonals at node `0` at most `3.237`, `tauFun` is
  `tau3` of two ears and a triangle.  The diagonals are not on lines through the origin
  (`annulus_nc`), and the angle of the triangle is not `π` (the inequality `6789182745`), so there is
  no use of `JKQEWGV`.  Then `terminal_pent_taum2`, with the inequality `2125338128`.
* `empty_5T1`, and `scsTerminals_of_one`: `ScsTerminals` from the system `scs_6T1` that is left.
-/
import Mathlib.Geometry.Euclidean.Inversion.Basic
import KeplerSample.PentTaum2
import KeplerSample.QuadTerminal4

namespace Kepler.Sample
open Set Function Real

/-! ### The diagonals of a pentagon -/

theorem cyc5_big {t a b c : ℝ} (ht : t * t = 4 + 2 * t) (h1 : 1 < t) (ha : t < a) (hb : t < b)
    (p : a * b ≤ 4 + 2 * c) : t < c := by
  nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hb),
    mul_pos (lt_trans zero_lt_one h1) (sub_pos.2 ha),
    mul_pos (lt_trans zero_lt_one h1) (sub_pos.2 hb)]

/-- Five numbers in a cycle, each with `2 * x + 4` at least the product of its neighbours: two
neighbours are at most the root `t` of `t * t = 4 + 2 * t`. -/
theorem cyc5 {t x0 x1 x2 x3 x4 : ℝ} (ht : t * t = 4 + 2 * t) (h1 : 1 < t)
    (p0 : x4 * x1 ≤ 4 + 2 * x0) (p1 : x0 * x2 ≤ 4 + 2 * x1) (p2 : x1 * x3 ≤ 4 + 2 * x2)
    (p3 : x2 * x4 ≤ 4 + 2 * x3) (p4 : x3 * x0 ≤ 4 + 2 * x4) :
    (x0 ≤ t ∧ x1 ≤ t) ∨ (x1 ≤ t ∧ x2 ≤ t) ∨ (x2 ≤ t ∧ x3 ≤ t) ∨ (x3 ≤ t ∧ x4 ≤ t) ∨
      (x4 ≤ t ∧ x0 ≤ t) := by
  by_contra h
  simp only [not_or, not_and, not_le] at h
  obtain ⟨a0, a1, a2, a3, a4⟩ := h
  have b0 : t < x0 := by
    by_contra c
    rw [not_lt] at c
    have c4 : t < x4 := by
      by_contra c'
      rw [not_lt] at c'
      linarith [a4 c']
    linarith [cyc5_big ht h1 c4 (a0 c) p0]
  have b1 : t < x1 := by
    by_contra c
    rw [not_lt] at c
    linarith [cyc5_big ht h1 b0 (a1 c) p1]
  have b2 : t < x2 := by
    by_contra c
    rw [not_lt] at c
    linarith [cyc5_big ht h1 b1 (a2 c) p2]
  have b3 : t < x3 := by
    by_contra c
    rw [not_lt] at c
    linarith [cyc5_big ht h1 b2 (a3 c) p3]
  have b4 : t < x4 := by
    by_contra c
    rw [not_lt] at c
    linarith [cyc5_big ht h1 b3 (a4 c) p4]
  have ht1 : 0 < t - 1 := by linarith
  nlinarith [mul_pos (sub_pos.2 b4) (sub_pos.2 b1), mul_pos (sub_pos.2 b0) (sub_pos.2 b2),
    mul_pos (sub_pos.2 b1) (sub_pos.2 b3), mul_pos (sub_pos.2 b2) (sub_pos.2 b4),
    mul_pos (sub_pos.2 b3) (sub_pos.2 b0), mul_pos ht1 (sub_pos.2 b0),
    mul_pos ht1 (sub_pos.2 b1), mul_pos ht1 (sub_pos.2 b2), mul_pos ht1 (sub_pos.2 b3),
    mul_pos ht1 (sub_pos.2 b4)]

/-- `VPWSHTO`: a pentagon with sides `2` has a node with both diagonals at most `t`. -/
theorem pent_diag {vv : ℕ → Space} (hper : periodic vv 5)
    (he : ∀ n, dist (vv n) (vv (n + 1)) = 2) {t : ℝ} (ht : t * t = 4 + 2 * t) (h1 : 1 < t) :
    ∃ i, dist (vv i) (vv (i + 2)) ≤ t ∧ dist (vv i) (vv (i + 3)) ≤ t := by
  have p5 : vv 5 = vv 0 := hper 0
  have p6 : vv 6 = vv 1 := hper 1
  have p7 : vv 7 = vv 2 := hper 2
  have e01 : dist (vv 0) (vv 1) = 2 := he 0
  have e12 : dist (vv 1) (vv 2) = 2 := he 1
  have e23 : dist (vv 2) (vv 3) = 2 := he 2
  have e34 : dist (vv 3) (vv 4) = 2 := he 3
  have e40 : dist (vv 4) (vv 0) = 2 := by
    have h : dist (vv 4) (vv 5) = 2 := he 4
    rwa [p5] at h
  have e10 : dist (vv 1) (vv 0) = 2 := by rw [dist_comm]; exact e01
  have e21 : dist (vv 2) (vv 1) = 2 := by rw [dist_comm]; exact e12
  have e32 : dist (vv 3) (vv 2) = 2 := by rw [dist_comm]; exact e23
  have e43 : dist (vv 4) (vv 3) = 2 := by rw [dist_comm]; exact e34
  have e04 : dist (vv 0) (vv 4) = 2 := by rw [dist_comm]; exact e40
  have q0 := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (vv 3) (vv 2) (vv 0) (vv 4)
  rw [e32, e04, e34, dist_comm (vv 2) (vv 0)] at q0
  have q1 := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (vv 0) (vv 4) (vv 2) (vv 1)
  rw [e04, e21, e01, dist_comm (vv 4) (vv 2)] at q1
  have q2 := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (vv 2) (vv 1) (vv 4) (vv 3)
  rw [e21, e43, e23, dist_comm (vv 1) (vv 4)] at q2
  have q3 := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (vv 4) (vv 3) (vv 1) (vv 0)
  rw [e43, e10, e40, dist_comm (vv 3) (vv 1)] at q3
  have q4 := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (vv 1) (vv 0) (vv 3) (vv 2)
  rw [e10, e32, e12, dist_comm (vv 0) (vv 3)] at q4
  rcases cyc5 (x0 := dist (vv 0) (vv 2)) (x1 := dist (vv 2) (vv 4)) (x2 := dist (vv 4) (vv 1))
    (x3 := dist (vv 1) (vv 3)) (x4 := dist (vv 3) (vv 0)) ht h1 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) with h | h | h | h | h
  · refine ⟨2, h.2, ?_⟩
    show dist (vv 2) (vv 5) ≤ t
    rw [p5, dist_comm]
    exact h.1
  · refine ⟨4, ?_, ?_⟩
    · show dist (vv 4) (vv 6) ≤ t
      rw [p6]
      exact h.2
    · show dist (vv 4) (vv 7) ≤ t
      rw [p7, dist_comm]
      exact h.1
  · refine ⟨1, h.2, ?_⟩
    show dist (vv 1) (vv 4) ≤ t
    rw [dist_comm]
    exact h.1
  · refine ⟨3, ?_, ?_⟩
    · show dist (vv 3) (vv 5) ≤ t
      rw [p5]
      exact h.2
    · show dist (vv 3) (vv 6) ≤ t
      rw [p6, dist_comm]
      exact h.1
  · refine ⟨0, h.2, ?_⟩
    show dist (vv 0) (vv 3) ≤ t
    rw [dist_comm]
    exact h.1

/-! ### The angle and the opposite edge -/

/-- `dih_y_mono`. -/
theorem dih_y_mono {y1 y2 y3 y4 y4' y5 y6 : ℝ} (h1 : 0 < y1) (h4 : 0 ≤ y4) (h44 : y4 ≤ y4')
    (hD : 0 < Flyspeck.delta_y y1 y2 y3 y4 y5 y6)
    (hD' : 0 ≤ Flyspeck.delta_y y1 y2 y3 y4' y5 y6) :
    Flyspeck.dih_y y1 y2 y3 y4 y5 y6 ≤ Flyspeck.dih_y y1 y2 y3 y4' y5 y6 := by
  simp only [Flyspeck.delta_y, Flyspeck.Derive.delta_x_eq] at hD hD'
  have hx : 0 < y1 * y1 := mul_pos h1 h1
  have hq : y4 * y4 ≤ y4' * y4' := mul_self_le_mul_self h4 h44
  have eU : FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6) ^ 2 +
      4 * (y1 * y1) * FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6) =
      FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ^ 2 +
      4 * (y1 * y1) * FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x4 FS.delta_x
    ring
  have eL : FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6) =
      FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
        2 * (y1 * y1) * (y4' * y4' - y4 * y4) := by
    unfold FS.delta_x4
    ring
  have E2 := fun h => Flyspeck.Derive.dih_y_eq (y2 := y2) (y3 := y3) (y4 := y4') (y5 := y5)
    (y6 := y6) h1 h
  have E3 := fun a b => dih_y_flat_neg (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4') (y5 := y5)
    (y6 := y6) a b
  rw [Flyspeck.Derive.dih_y_eq h1 hD]
  unfold FS.dih_x at E2 ⊢
  generalize Flyspeck.dih_y y1 y2 y3 y4' y5 y6 = R at *
  generalize FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = D at *
  generalize FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6) = D' at *
  generalize FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = d at *
  generalize FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6) = d' at *
  generalize y1 * y1 = x at *
  have hdd : d' ≤ d := by
    rw [eL]
    nlinarith [mul_nonneg hx.le (sub_nonneg.2 hq)]
  rcases eq_or_lt_of_le hD' with hz | hpos
  · have hne : d ^ 2 < d' ^ 2 := by
      rw [← hz] at eU
      nlinarith [mul_pos hx hD]
    rcases lt_trichotomy d' 0 with hn | hn | hn
    · rw [E3 hz.symm hn]
      linarith [arctan_lt_pi_div_two (-d / √(4 * x * D))]
    · rw [hn] at hne
      nlinarith [sq_nonneg d]
    · nlinarith
  · rw [E2 hpos]
    have hs : 0 < √(4 * x * D) := sqrt_pos.2 (by positivity)
    have hs' : 0 < √(4 * x * D') := sqrt_pos.2 (by positivity)
    have key : -d / √(4 * x * D) ≤ -d' / √(4 * x * D') := by
      rw [div_le_div_iff₀ hs hs']
      rcases le_total 0 d with a | a
      · rcases le_total 0 d' with b | b
        · have hss : √(4 * x * D) ≤ √(4 * x * D') :=
            sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.2 hdd) (add_nonneg a b)])
          nlinarith [mul_nonneg (sub_nonneg.2 hdd) hs'.le, mul_nonneg b (sub_nonneg.2 hss)]
        · nlinarith [mul_nonneg a hs'.le, mul_nonneg (neg_nonneg.2 b) hs.le]
      · have hss : √(4 * x * D') ≤ √(4 * x * D) :=
          sqrt_le_sqrt (by
            nlinarith [mul_nonneg (sub_nonneg.2 hdd) (add_nonneg (neg_nonneg.2 a)
              (neg_nonneg.2 (hdd.trans a)))])
        nlinarith [mul_nonneg (neg_nonneg.2 a) (sub_nonneg.2 hss),
          mul_nonneg (sub_nonneg.2 hdd) hs.le]
    linarith [arctan_strictMono.monotone key]

/-! ### Rotation of the sequence -/

section seq
variable {vv : ℕ → Space}

theorem per_mul {k : ℕ} (hper : periodic vv k) (m n : ℕ) : vv (n + m * k) = vv n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]

theorem shift5 (hper : periodic vv 5) (i n : ℕ) : vv (i + (n + 4 * i)) = vv n := by
  rw [show i + (n + 4 * i) = n + i * 5 by ring]
  exact per_mul hper i n

theorem nodes_shift (hper : periodic vv 5) (i : ℕ) :
    Scs.nodes (fun n => vv (i + n)) = Scs.nodes vv := by
  unfold Scs.nodes
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨i + n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n + 4 * i, shift5 hper i n⟩

theorem edges_shift (hper : periodic vv 5) (i : ℕ) :
    Scs.edges (fun n => vv (i + n)) = Scs.edges vv := by
  unfold Scs.edges
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨i + n, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n + 4 * i, ?_⟩
    show ({vv (i + (n + 4 * i)), vv (i + (n + 4 * i + 1))} : Set Space) = {vv n, vv (n + 1)}
    rw [shift5 hper, show i + (n + 4 * i + 1) = i + (n + 1 + 4 * i) by ring, shift5 hper]

theorem darts_shift (hper : periodic vv 5) (i : ℕ) :
    Scs.darts (fun n => vv (i + n)) = Scs.darts vv := by
  unfold Scs.darts
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨i + n, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n + 4 * i, ?_⟩
    show (vv (i + (n + 4 * i)), vv (i + (n + 4 * i + 1))) = (vv n, vv (n + 1))
    rw [shift5 hper, show i + (n + 4 * i + 1) = i + (n + 1 + 4 * i) by ring, shift5 hper]

theorem tauFun_pent (hper : periodic vv 5) (hinj : ∀ i j, vv i = vv j → i % 5 = j % 5)
    (hc : convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv)) :
    tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) =
      Flyspeck.rho ‖vv 0‖ * dihV 0 (vv 0) (vv 1) (vv 4) +
        Flyspeck.rho ‖vv 1‖ * dihV 0 (vv 1) (vv 2) (vv 0) +
        Flyspeck.rho ‖vv 2‖ * dihV 0 (vv 2) (vv 3) (vv 1) +
        Flyspeck.rho ‖vv 3‖ * dihV 0 (vv 3) (vv 4) (vv 2) +
        Flyspeck.rho ‖vv 4‖ * dihV 0 (vv 4) (vv 0) (vv 3) - (π + sol0) * 3 := by
  have p5 : vv 5 = vv 0 := hper 0
  have p6 : vv 6 = vv 1 := hper 1
  have p7 : vv 7 = vv 2 := hper 2
  have p8 : vv 8 = vv 3 := hper 3
  rw [tauFun_eq (k := 5) (by norm_num) hper hinj hc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rhoFun_eq]
  norm_num
  rw [p5, p6, p7, p8]

/-- An unadorned system with more than three nodes has no minimizer if `tauFun` is at least its
constant on its configurations (`quad_arrow`, for any number of nodes). -/
theorem unadorned_arrow {k : ℕ} (hk : 3 < k) {d : ℝ} {a b : ℕ → ℕ → ℝ}
    (hpos : ∀ i j, i % k ≠ j % k → 0 < a i j)
    (H : ∀ vv : ℕ → Space, Scs.nodes vv ⊆ ballAnnulus → periodic vv k →
      (∀ i j, a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ b i j) →
      (∀ i j, vv i = vv j → i % k = j % k) →
      convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) →
      d ≤ tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv)) :
    scsArrow {mkUnadorned k d a b} ∅ := by
  refine ⟨fun s hs => absurd hs (by simp), Or.inl ?_⟩
  intro s hs
  rw [mem_singleton_iff] at hs
  subst hs
  apply subset_empty_iff.1
  rintro vv ⟨⟨⟨hB, -, hneg⟩, -⟩, -⟩
  exfalso
  rw [taustar_unadorned hk] at hneg
  have := H vv hB.1 hB.2.1 hB.2.2.1 (BBs_inj hpos hB) (BBs_convex hk hB)
  linarith

end seq

/-! ### The terminal pentagon -/

section terminals
variable (tm : Flyspeck.P_main_nonlinear_terminal_v11)
include tm

/-- The pentagon with the two diagonals at node `0` at most `3.237`. -/
theorem pent_core {vv : ℕ → Space} (hper : periodic vv 5)
    (hinj : ∀ i j, vv i = vv j → i % 5 = j % 5)
    (hc : convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv))
    (nb : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25) (he : ∀ n, dist (vv n) (vv (n + 1)) = 2)
    (hd : ∀ n, 301 / 100 ≤ dist (vv n) (vv (n + 2)))
    (h02 : dist (vv 0) (vv 2) ≤ 3237 / 1000) (h03 : dist (vv 0) (vv 3) ≤ 3237 / 1000) :
    77 / 125 < tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) := by
  have p5 : vv 5 = vv 0 := hper 0
  have p6 : vv 6 = vv 1 := hper 1
  have p7 : vv 7 = vv 2 := hper 2
  have e01 : dist (vv 0) (vv 1) = 2 := he 0
  have e12 : dist (vv 1) (vv 2) = 2 := he 1
  have e23 : dist (vv 2) (vv 3) = 2 := he 2
  have e34 : dist (vv 3) (vv 4) = 2 := he 3
  have e40 : dist (vv 4) (vv 0) = 2 := by
    have h : dist (vv 4) (vv 5) = 2 := he 4
    rwa [p5] at h
  have e10 : dist (vv 1) (vv 0) = 2 := by rw [dist_comm]; exact e01
  have e43 : dist (vv 4) (vv 3) = 2 := by rw [dist_comm]; exact e34
  have e04 : dist (vv 0) (vv 4) = 2 := by rw [dist_comm]; exact e40
  have l02 : 301 / 100 ≤ dist (vv 0) (vv 2) := hd 0
  have l03 : 301 / 100 ≤ dist (vv 0) (vv 3) := by
    have h : 301 / 100 ≤ dist (vv 3) (vv 5) := hd 3
    rwa [p5, dist_comm] at h
  have l14 : 301 / 100 ≤ dist (vv 1) (vv 4) := by
    have h : 301 / 100 ≤ dist (vv 4) (vv 6) := hd 4
    rwa [p6, dist_comm] at h
  have nc01 := annulus_nc (nb 0) (nb 1) (by linarith) (by linarith)
  have nc02 := annulus_nc (nb 0) (nb 2) (by linarith) (by linarith)
  have nc03 := annulus_nc (nb 0) (nb 3) (by linarith) (by linarith)
  have nc04 := annulus_nc (nb 0) (nb 4) (by linarith) (by linarith)
  have nc12 := annulus_nc (nb 1) (nb 2) (by linarith) (by linarith)
  have nc23 := annulus_nc (nb 2) (nb 3) (by linarith) (by linarith)
  have nc34 := annulus_nc (nb 3) (nb 4) (by linarith) (by linarith)
  have nc20 : ¬ Collinear ℝ {0, vv 2, vv 0} := by rw [pair_comm]; exact nc02
  have nc30 : ¬ Collinear ℝ {0, vv 3, vv 0} := by rw [pair_comm]; exact nc03
  have b1 := nb 0
  have bu := nb 1
  have b2 := nb 2
  have b3 := nb 3
  have bv := nb 4
  have b5 : 301 / 100 ≤ dist (vv 0) (vv 3) ∧ dist (vv 0) (vv 3) ≤ 3237 / 1000 := ⟨l03, h03⟩
  have b6 : 301 / 100 ≤ dist (vv 0) (vv 2) ∧ dist (vv 0) (vv 2) ≤ 3237 / 1000 := ⟨l02, h02⟩
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  have t2' : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 63 / 25 := ⟨le_rfl, by norm_num⟩
  -- the angles at the nodes
  have N0a : dihV 0 (vv 0) (vv 1) (vv 4) =
      dihV 0 (vv 0) (vv 1) (vv 2) + dihV 0 (vv 0) (vv 2) (vv 4) :=
    node_split (k := 5) (by norm_num) hper hinj hc 0 2 nc02
  have N2 : dihV 0 (vv 2) (vv 3) (vv 6) =
      dihV 0 (vv 2) (vv 3) (vv 0) + dihV 0 (vv 2) (vv 0) (vv 6) :=
    node_split (k := 5) (by norm_num) hper hinj hc 2 0 nc20
  have N3 : dihV 0 (vv 3) (vv 4) (vv 7) =
      dihV 0 (vv 3) (vv 4) (vv 0) + dihV 0 (vv 3) (vv 0) (vv 7) :=
    node_split (k := 5) (by norm_num) hper hinj hc 3 0 nc30
  rw [p6] at N2
  rw [p7] at N3
  have T23 : 0 ≤ triple (vv 0) (vv 2) (vv 3) := by
    rw [triple_rot]
    exact triple_nonneg_seq (k := 5) (by norm_num) hper hinj hc 2 0
  have T34 : 0 ≤ triple (vv 0) (vv 3) (vv 4) := by
    rw [triple_rot]
    exact triple_nonneg_seq (k := 5) (by norm_num) hper hinj hc 3 0
  have T24 : 0 ≤ triple (vv 0) (vv 2) (vv 4) := by
    have h : 0 ≤ triple (vv 4) (vv 5) (vv 2) :=
      triple_nonneg_seq (k := 5) (by norm_num) hper hinj hc 4 2
    rwa [p5, triple_rot] at h
  have A := azim_le_pi_of_triple nc02 nc03 T23
  have B := azim_le_pi_of_triple nc03 nc04 T34
  have C := azim_le_pi_of_triple nc02 nc04 T24
  have D23 := dihV_eq_dih_y_nc nc02 nc03
  rw [e23] at D23
  have k1 := tm.i6789182745 ‖vv 0‖ ‖vv 2‖ ‖vv 3‖ 2 (dist (vv 0) (vv 3)) (dist (vv 0) (vv 2))
  simp only [Flyspeck.ineq] at k1
  have k1 := k1 b1 b2 b3 t2 b5 b6
  have N0b : dihV 0 (vv 0) (vv 2) (vv 4) =
      dihV 0 (vv 0) (vv 2) (vv 3) + dihV 0 (vv 0) (vv 3) (vv 4) := by
    rw [← azim_eq_dihV nc02 nc04 C, ← azim_eq_dihV nc02 nc03 A, ← azim_eq_dihV nc03 nc04 B]
    rcases azim_add nc02 nc03 nc04 with e | e
    · exact e.symm
    · exfalso
      have hA : azim 0 (vv 0) (vv 2) (vv 3) = π := by
        linarith [azim_nonneg 0 (vv 0) (vv 2) (vv 4), pi_pos]
      rw [azim_eq_dihV nc02 nc03 A, D23] at hA
      linarith [pi_gt_three]
  have hT : tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) =
      tau3 (vv 0) (vv 1) (vv 2) + tau3 (vv 0) (vv 2) (vv 3) + tau3 (vv 0) (vv 3) (vv 4) := by
    rw [tauFun_pent hper hinj hc, N0a, N0b, N2, N3]
    unfold tau3
    ring
  -- the functions of the lengths
  have D14 := dihV_eq_dih_y_nc nc01 nc04
  have D12 := dihV_eq_dih_y_nc nc01 nc02
  have D34 := dihV_eq_dih_y_nc nc03 nc04
  have T1 := tau3_eq_taum_nc nc01 nc02 nc12
  have T2 := tau3_eq_taum_nc nc02 nc03 nc23
  have T3 := tau3_eq_taum_nc nc03 nc04 nc34
  have G1 := delta_y_nonneg (vv 1) (vv 0) (vv 2)
  have G3 := delta_y_nonneg (vv 4) (vv 0) (vv 3)
  have G0 := delta_y_nonneg (vv 0) (vv 1) (vv 4)
  simp only [e01, e12, e23, e34, e04, e10, e43, e40] at D14 D12 D34 T1 T2 T3 G1 G3 G0
  rw [hT, T1, T2, T3]
  clear hT T1 T2 T3 nb
  generalize ‖vv 0‖ = y1 at *
  generalize ‖vv 1‖ = u at *
  generalize ‖vv 2‖ = y2 at *
  generalize ‖vv 3‖ = y3 at *
  generalize ‖vv 4‖ = v at *
  generalize dist (vv 0) (vv 2) = y6 at *
  generalize dist (vv 0) (vv 3) = y5 at *
  generalize dist (vv 1) (vv 4) = w at *
  have k2 := tm.i2125338128 u v y1 2 2 (301 / 100)
  simp only [Flyspeck.ineq] at k2
  have k2 := k2 bu bv b1 t2' t2' ⟨by norm_num, le_rfl⟩
  have hpos : 0 < Flyspeck.delta_y y1 u v (301 / 100) 2 2 := by
    have e : Flyspeck.delta_y y1 u v (301 / 100) 2 2 = Flyspeck.delta_y u v y1 2 2 (301 / 100) := by
      unfold Flyspeck.delta_y Flyspeck.delta_x
      ring
    rw [e]
    exact k2
  have M := dih_y_mono (y4 := 301 / 100) (y4' := w) (by linarith [b1.1]) (by norm_num) l14 hpos G0
  rw [dih_y_sym y1 y2 u 2 2 y6] at D12
  have hang : Flyspeck.dih_y y1 u v (301 / 100) 2 2 ≤ Flyspeck.dih_y y1 y2 y3 2 y5 y6 +
      Flyspeck.dih_y y1 y2 u 2 2 y6 + Flyspeck.dih_y y1 y3 v 2 2 y5 := by
    linarith
  have key := terminal_pent_taum2 tm b1 b2 b3 b5 b6 bu bv G1 G3 hang
  rw [taum_12 y1 u y2 2 y6 2, taum_rot2 y1 y3 v 2 2 y5] at key
  exact key

/-- `empty_5T1`, from `VPWSHTO`, `terminal_pent_taum2` and the inequalities `6789182745`,
`2125338128`. -/
theorem empty_5T1 : scsArrow {scs_5T1} ∅ := by
  have c1 := cstab_eq
  unfold scs_5T1
  apply unadorned_arrow (k := 5) (by norm_num)
  · intro i j h
    unfold csAdj
    simp only [h, ↓reduceIte]
    split_ifs
    · norm_num
    · rw [c1]; norm_num
  intro vv hV hper hb hinj hc
  have nb : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25 := fun i => by
    have := annulus_norm (hV ⟨i, rfl⟩)
    exact ⟨this.1, by linarith [this.2]⟩
  have he : ∀ n, dist (vv n) (vv (n + 1)) = 2 := fun n => by
    have h := hb n (n + 1)
    simp only [csAdj, show ¬ n % 5 = (n + 1) % 5 by omega, ↓reduceIte, true_or] at h
    exact le_antisymm h.2 h.1
  have hd : ∀ n, 301 / 100 ≤ dist (vv n) (vv (n + 2)) := fun n => by
    have h := (hb n (n + 2)).1
    simp only [csAdj, show ¬ n % 5 = (n + 2) % 5 by omega,
      show ¬ ((n + 2) % 5 = (n + 1) % 5 ∨ (n + 2 + 1) % 5 = n % 5) by omega, ↓reduceIte] at h
    rwa [c1] at h
  have s5 : √5 * √5 = 5 := mul_self_sqrt (by norm_num)
  have s5p : 0 < √5 := sqrt_pos.2 (by norm_num)
  have s5u : √5 ≤ 2237 / 1000 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  obtain ⟨i, h2, h3⟩ := pent_diag (t := 1 + √5) hper he (by nlinarith) (by linarith)
  have key := pent_core tm (vv := fun n => vv (i + n))
    (fun n => by
      show vv (i + (n + 5)) = vv (i + n)
      rw [← add_assoc]
      exact hper _)
    (fun a b e => by
      have := hinj (i + a) (i + b) e
      omega)
    (by rw [nodes_shift hper, edges_shift hper, darts_shift hper]; exact hc)
    (fun n => nb (i + n)) (fun n => he (i + n)) (fun n => hd (i + n))
    (by show dist (vv (i + 0)) (vv (i + 2)) ≤ 3237 / 1000; rw [add_zero]; linarith)
    (by show dist (vv (i + 0)) (vv (i + 3)) ≤ 3237 / 1000; rw [add_zero]; linarith)
  rw [nodes_shift hper, edges_shift hper, darts_shift hper] at key
  have e : (0.616 : ℝ) = 77 / 125 := by norm_num
  rw [e]
  exact key.le

/-- The terminal systems, from the nonlinear inequalities and the system `scs_6T1`. -/
theorem scsTerminals_of_one (t6T1 : scsArrow {scs_6T1} ∅) : ScsTerminals :=
  scsTerminals_of_two tm t6T1 (empty_5T1 tm)

end terminals

end Kepler.Sample
