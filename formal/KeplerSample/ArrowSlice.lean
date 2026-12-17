/-
Sample port: a polygon cut along a diagonal (`LKGRQUI`, `local/LKGRQUI.hl`).

* `quad4 x y z t`: the sequence of period 4 of four points; `quad4_poly`: four nodes of a
  polygon, in cyclic order, are a polygon.
* `tauS_four`, `tauS_five`: the sums of `tau`.
* `pent_slice`: `tauS` of a pentagon is `tau3` of the triangle on the diagonal `(c, c + 2)` and
  `tauS` of the quadrilateral on its other side.
* `quad_slice_02`, `quad_slice_13`: a quadrilateral is two triangles.
-/
import KeplerSample.ArrowPent

namespace Kepler.Sample
open Set Function Real

local notation "s8" => Flyspeck.sqrt8

section
variable {vv : ℕ → Space} {k : ℕ}

theorem periodic_add_mul (hper : periodic vv k) (x n : ℕ) : vv (x + k * n) = vv x := by
  induction n with
  | zero => simp
  | succ n ih => rw [show x + k * (n + 1) = x + k * n + k by ring, hper, ih]

theorem poly_nc (hP : PolyCond k vv) (i j : ℕ) (h2 : 2 ≤ dist (vv i) (vv j))
    (h4 : dist (vv i) (vv j) < 4) : ¬ Collinear ℝ {0, vv i, vv j} := by
  have hi := annulus_norm (hP.2.1 i)
  have hj := annulus_norm (hP.2.1 j)
  exact annulus_nc ⟨hi.1, by linarith [hi.2]⟩ ⟨hj.1, by linarith [hj.2]⟩ h2 h4

/-- The sequence of period 4 of four points. -/
def quad4 (x y z t : Space) (i : ℕ) : Space :=
  if i % 4 = 0 then x else if i % 4 = 1 then y else if i % 4 = 2 then z else t

theorem quad4_periodic (x y z t : Space) : periodic (quad4 x y z t) 4 := by
  intro i
  simp [quad4, Nat.add_mod_right]

/-- The indices of four nodes. -/
def sel4f (a b c d k : ℕ) (i : ℕ) : ℕ :=
  (if i % 4 = 0 then a else if i % 4 = 1 then b else if i % 4 = 2 then c else d) + k * (i / 4)

theorem quad4_sel (hper : periodic vv k) (a b c d : ℕ) :
    quad4 (vv a) (vv b) (vv c) (vv d) = fun i => vv (sel4f a b c d k i) := by
  funext i
  unfold quad4 sel4f
  rw [periodic_add_mul hper]
  split_ifs <;> rfl

/-- Four nodes of a polygon, in cyclic order. -/
theorem quad4_poly (hP : PolyCond k vv) (hC : Cyc k vv) {a b c d : ℕ} (h1 : a < b) (h2 : b < c)
    (h3 : c < d) (h4 : d < a + k) (d1 : dist (vv a) (vv b) ≤ 3.01)
    (d2 : dist (vv b) (vv c) ≤ 3.01) (d3 : dist (vv c) (vv d) ≤ 3.01)
    (d4 : dist (vv d) (vv a) ≤ 3.01) : PolyCond 4 (quad4 (vv a) (vv b) (vv c) (vv d)) := by
  have hper := hP.1
  rw [quad4_sel hper]
  have cases4 : ∀ i : ℕ, (i % 4 = 0 ∧ (i + 1) % 4 = 1 ∧ (i + 1) / 4 = i / 4) ∨
      (i % 4 = 1 ∧ (i + 1) % 4 = 2 ∧ (i + 1) / 4 = i / 4) ∨
      (i % 4 = 2 ∧ (i + 1) % 4 = 3 ∧ (i + 1) / 4 = i / 4) ∨
      (i % 4 = 3 ∧ (i + 1) % 4 = 0 ∧ (i + 1) / 4 = i / 4 + 1) := fun i => by omega
  refine sub_poly (by norm_num) hP hC ?_ ?_ ?_
  · intro i
    unfold sel4f
    rcases cases4 i with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
      simp only [e1, e2, e3] <;> norm_num
    · exact h1
    · exact h2
    · exact h3
    · rw [Nat.mul_add, Nat.mul_one]
      omega
  · intro i
    unfold sel4f
    rw [Nat.add_mod_right, Nat.add_div_right _ (by norm_num)]
    ring
  · intro i
    unfold sel4f
    rcases cases4 i with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
      simp only [e1, e2, e3] <;> norm_num <;>
      rw [periodic_add_mul hper, periodic_add_mul hper] <;> linarith

theorem tauS_four (hper : periodic vv 4) :
    tauS 4 vv = Flyspeck.rho ‖vv 0‖ * dihV 0 (vv 0) (vv 1) (vv 3) +
      Flyspeck.rho ‖vv 1‖ * dihV 0 (vv 1) (vv 2) (vv 0) +
      Flyspeck.rho ‖vv 2‖ * dihV 0 (vv 2) (vv 3) (vv 1) +
      Flyspeck.rho ‖vv 3‖ * dihV 0 (vv 3) (vv 0) (vv 2) - (π + sol0) * 2 := by
  have p4 : vv 4 = vv 0 := hper 0
  have p5 : vv 5 = vv 1 := hper 1
  have p6 : vv 6 = vv 2 := hper 2
  unfold tauS
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rhoFun_eq]
  norm_num
  rw [p4, p5, p6]

theorem tauS_five (hper : periodic vv 5) :
    tauS 5 vv = Flyspeck.rho ‖vv 0‖ * dihV 0 (vv 0) (vv 1) (vv 4) +
      Flyspeck.rho ‖vv 1‖ * dihV 0 (vv 1) (vv 2) (vv 0) +
      Flyspeck.rho ‖vv 2‖ * dihV 0 (vv 2) (vv 3) (vv 1) +
      Flyspeck.rho ‖vv 3‖ * dihV 0 (vv 3) (vv 4) (vv 2) +
      Flyspeck.rho ‖vv 4‖ * dihV 0 (vv 4) (vv 0) (vv 3) - (π + sol0) * 3 := by
  have p5 : vv 5 = vv 0 := hper 0
  have p6 : vv 6 = vv 1 := hper 1
  have p7 : vv 7 = vv 2 := hper 2
  have p8 : vv 8 = vv 3 := hper 3
  unfold tauS
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rhoFun_eq]
  norm_num
  rw [p5, p6, p7, p8]

theorem tauS_quad4 (x y z t : Space) :
    tauS 4 (quad4 x y z t) = Flyspeck.rho ‖x‖ * dihV 0 x y t + Flyspeck.rho ‖y‖ * dihV 0 y z x +
      Flyspeck.rho ‖z‖ * dihV 0 z t y + Flyspeck.rho ‖t‖ * dihV 0 t x z - (π + sol0) * 2 := by
  rw [tauS_four (quad4_periodic x y z t)]
  simp [quad4]

theorem tauS_quad4_rot (x y z t : Space) : tauS 4 (quad4 x y z t) = tauS 4 (quad4 y z t x) := by
  rw [tauS_quad4, tauS_quad4]
  ring

/-- A pentagon cut along the diagonal `(0, 2)`. -/
theorem pent_slice0 (hP : PolyCond 5 vv) (hz : ¬ Collinear ℝ {0, vv 0, vv 2}) :
    tauS 5 vv = tau3 (vv 0) (vv 1) (vv 2) + tauS 4 (quad4 (vv 0) (vv 2) (vv 3) (vv 4)) := by
  have hper := hP.1
  have hc := polyCond_convex (by norm_num) hP
  have hinj := poly_inj hP
  have p6 : vv 6 = vv 1 := hper 1
  have hz' : ¬ Collinear ℝ {0, vv 2, vv 0} := nc_swap hz
  have N0 : dihV 0 (vv 0) (vv 1) (vv 4) =
      dihV 0 (vv 0) (vv 1) (vv 2) + dihV 0 (vv 0) (vv 2) (vv 4) :=
    node_split (k := 5) (by norm_num) hper hinj hc 0 2 hz
  have N2 : dihV 0 (vv 2) (vv 3) (vv 6) =
      dihV 0 (vv 2) (vv 3) (vv 0) + dihV 0 (vv 2) (vv 0) (vv 6) :=
    node_split (k := 5) (by norm_num) hper hinj hc 2 0 hz'
  rw [p6] at N2
  rw [tauS_five hper, tauS_quad4, N0, N2]
  unfold tau3
  ring

/-- A pentagon cut along the diagonal `(c, c + 2)`. -/
theorem pent_slice (hP : PolyCond 5 vv) (c : ℕ) (hz : ¬ Collinear ℝ {0, vv c, vv (c + 2)}) :
    tauS 5 vv = tau3 (vv c) (vv (c + 1)) (vv (c + 2)) +
      tauS 4 (quad4 (vv c) (vv (c + 2)) (vv (c + 3)) (vv (c + 4))) := by
  have hz' : ¬ Collinear ℝ {0, (fun i => vv (i + c)) 0, (fun i => vv (i + c)) 2} := by
    show ¬ Collinear ℝ {0, vv (0 + c), vv (2 + c)}
    rw [zero_add, add_comm 2 c]
    exact hz
  have h := pent_slice0 (shift_poly hP c) hz'
  rw [tauS_shift hP.1 c] at h
  simp only [zero_add] at h
  rw [add_comm 1 c, add_comm 2 c, add_comm 3 c, add_comm 4 c] at h
  exact h

theorem quad_slice_02 (hP : PolyCond 4 vv) (hz : ¬ Collinear ℝ {0, vv 0, vv 2}) :
    tauS 4 vv = tau3 (vv 0) (vv 1) (vv 2) + tau3 (vv 2) (vv 3) (vv 0) := by
  have hc := polyCond_convex (by norm_num) hP
  unfold tauS
  rw [← tauFun_eq (k := 4) (by norm_num) hP.1 (poly_inj hP) hc]
  exact quad_split_02 hP.1 (poly_inj hP) hc hz

theorem quad_slice_13 (hP : PolyCond 4 vv) (hz : ¬ Collinear ℝ {0, vv 1, vv 3}) :
    tauS 4 vv = tau3 (vv 1) (vv 2) (vv 3) + tau3 (vv 3) (vv 0) (vv 1) := by
  have hc := polyCond_convex (by norm_num) hP
  unfold tauS
  rw [← tauFun_eq (k := 4) (by norm_num) hP.1 (poly_inj hP) hc]
  exact quad_split_13 hP.1 (poly_inj hP) hc hz

end

end Kepler.Sample
