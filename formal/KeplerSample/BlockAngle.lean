/-
The first half of the main statement, stage 42: the angle of a block as a function of the
distances (for `OXLZLEZ`; Flyspeck `ORDER_AZIM_SUM2Pi0`, `AZIM_ZERO_SHIFT`,
`c_4_azim_mcell_dih_y` and part of `CC_3_PROPS` in `packing/OXLZLEZ3.hl`, with other proofs).

* `LeafEnum.block_azim`: the angle of the block `i` is the azimuth angle from the leaf `f i`
  to the leaf `f (i + 1)`.
* `LeafEnum.block_dih`: when that angle is less than `π`, the points `u, v, f i, f (i + 1)`
  are not in a plane and the angle is `dih_y` of their six distances.
-/
import KeplerSample.Cell23

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

theorem block_angle_pos (E : LeafEnum V u v n f) {i : ℕ} (hi : i < n) :
    0 < E.hi i - az u v (f 0) (f i) := by
  have := E.az_lt_hi hi
  linarith

/-- The angle of a block is the azimuth angle between its two leaves. -/
theorem block_azim (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) :
    E.hi i - az u v (f 0) (f i) = azim 0 (v - u) (f i - u) (f (i + 1) - u) := by
  have nc0 := leaf_nc hP hS (E.leaf hP 0)
  have nci := leaf_nc hP hS (E.leaf hP i)
  have ncj := leaf_nc hP hS (E.leaf hP (i + 1))
  have a1 : az u v (f 0) (f i) = azim 0 (v - u) (f 0 - u) (f i - u) := rfl
  unfold LeafEnum.hi
  split_ifs with h1
  · have a2 : az u v (f 0) (f (i + 1)) = azim 0 (v - u) (f 0 - u) (f (i + 1) - u) := rfl
    have hle := (E.mono i (i + 1) (by omega) h1).le
    rw [a1, a2] at hle ⊢
    exact (azim_sub nc0 nci ncj hle).symm
  · have e : f (i + 1) = f 0 := by rw [show i + 1 = n by omega]; exact E.per_n
    have h2 := E.two_le hP
    have hpos : 0 < az u v (f 0) (f i) := by
      have := E.mono 0 i (by omega) hi
      rw [E.az_zero hP hS] at this
      exact this
    have hs := azim_self nc0 (x := 0) (v := v - u)
    have hnn := azim_nonneg 0 (v - u) (f i - u) (f 0 - u)
    have hlt := az_lt u v (f 0) (f i)
    rw [e]
    rcases azim_add nc0 nci nc0 with h' | h'
    · rw [hs] at h'
      rw [a1] at hpos
      linarith
    · rw [hs] at h'
      rw [a1]
      linarith

/-- When the angle of a block is less than `π`, it is `dih_y` of the six distances. -/
theorem block_dih (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) (hlt : E.hi i - az u v (f 0) (f i) < π) :
    0 < triple (v - u) (f i - u) (f (i + 1) - u) ∧
      E.hi i - az u v (f 0) (f i) =
        Flyspeck.dih_y (dist u v) (dist u (f i)) (dist u (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist v (f (i + 1))) (dist v (f i)) := by
  have nci := leaf_nc hP hS (E.leaf hP i)
  have ncj := leaf_nc hP hS (E.leaf hP (i + 1))
  have hpos := E.block_angle_pos hi
  have ha := E.block_azim hP hS hi
  rw [ha] at hpos hlt
  obtain ⟨k, -, hk, e⟩ := triple_eq_sin nci (f (i + 1) - u)
  have hT : 0 < triple (v - u) (f i - u) (f (i + 1) - u) := by
    rw [e]
    exact mul_pos (hk ncj) (sin_pos_of_pos_of_lt_pi hpos hlt)
  refine ⟨hT, ?_⟩
  rw [ha, azim_dihV hT, ← dihV_origin, dihV_dih_y hT.ne']

end LeafEnum

end Kepler.Sample
