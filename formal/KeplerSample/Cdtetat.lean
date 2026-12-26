/-
Sample port of Flyspeck's `CDTETAT` and `SZIPOAS` (`tame/CDTETAT.hl`): the types of the nodes of
a contravening packing, and `tame_11b`.

* `CDTETAT_lemma1`: the pairs `(p, t)` of numbers with `0.852 p + 1.15 t ≤ 2 π` and
  `2 π < 1.9 p + π t`;
* `node_ineqs`: these two inequalities at a node, with `p` the number of darts in triangles and
  `t` the number of the other darts, and the number of darts of the node;
* `CDTETAT`: for a node of type `(p, q, r)`, the pair `(p, q + r)` is one of twenty;
* `SZIPOAS`: `tame_11b`, a node has at most seven darts;
* `tame_of_gaps5`: `MQMSMAB` from the three parts that are proved in later files.

The nonlinear inequalities `5735387903`, `5490182221` and `2570626711` are hypotheses.
-/
import KeplerSample.TauBounds

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space}

/-! ### Sums over a finite set -/

theorem card_le_finsum {α : Type*} {s : Set α} (hfin : s.Finite) {f : α → ℝ} {c : ℝ}
    (hb : ∀ y ∈ s, c ≤ f y) : s.ncard * c ≤ ∑ᶠ y ∈ s, f y := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ncard_eq_toFinset_card _ hfin]
  have := Finset.card_nsmul_le_sum hfin.toFinset f c
    (fun y hy => hb y ((Finite.mem_toFinset hfin).1 hy))
  rwa [nsmul_eq_mul] at this

theorem finsum_le_card {α : Type*} {s : Set α} (hfin : s.Finite) {f : α → ℝ} {c : ℝ}
    (hb : ∀ y ∈ s, f y ≤ c) : ∑ᶠ y ∈ s, f y ≤ s.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ncard_eq_toFinset_card _ hfin]
  have := Finset.sum_le_card_nsmul hfin.toFinset f c
    (fun y hy => hb y ((Finite.mem_toFinset hfin).1 hy))
  rwa [nsmul_eq_mul] at this

theorem finsum_lt_card {α : Type*} {s : Set α} (hfin : s.Finite) {f : α → ℝ} {c : ℝ}
    (hb : ∀ y ∈ s, f y < c) : ∑ᶠ y ∈ s, f y < s.ncard * c ∨ (s.ncard : ℝ) = 0 := by
  by_cases h0 : s = ∅
  · right
    simp [h0]
  · left
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ncard_eq_toFinset_card _ hfin]
    have := Finset.sum_lt_sum_of_nonempty (s := hfin.toFinset) (f := f) (g := fun _ => c)
      (by rw [Finite.toFinset_nonempty]; exact nonempty_iff_ne_empty.2 h0)
      (fun y hy => hb y ((Finite.mem_toFinset hfin).1 hy))
    rwa [Finset.sum_const, nsmul_eq_mul] at this

theorem finsum_one {α : Type*} {s : Set α} (hfin : s.Finite) :
    ∑ᶠ _y ∈ s, (1 : ℝ) = s.ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ncard_eq_toFinset_card _ hfin]
  simp

/-! ### The arithmetic -/

/-- `CDTETAT_lemma1`. -/
theorem CDTETAT_lemma1 {p t : ℕ} (h1 : (p : ℝ) * (213 / 250) + t * (23 / 20) ≤ 2 * π)
    (h2 : 2 * π < p * (19 / 10) + t * π) :
    (p, t) ∈ ({(0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (3, 1),
      (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0), (6, 1), (7, 0)} :
        Set (ℕ × ℕ)) := by
  have hlo := pi_gt_d4
  have hhi := pi_lt_d4
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hp : p ≤ 7 := by
    have : (p : ℝ) < 8 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have ht : t ≤ 5 := by
    have : (t : ℝ) < 6 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  interval_cases p <;> interval_cases t <;>
    first
    | (simp; done)
    | (exfalso
       simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add,
         add_zero] at h1 h2
       linarith)

/-! ### The darts of a node -/

/-- The two inequalities of `CDTETAT` at a node, and the number of its darts. -/
theorem node_ineqs (h : contravening V) (i1 : Flyspeck.r_5735387903)
    (i2 : Flyspeck.r_5490182221) (i3 : Flyspeck.r_2570626711) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) :
    ((((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d).ncard : ℝ) * (213 / 250) +
        ((((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 4) d).ncard +
          ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n ≥ 5) d).ncard : ℕ) : ℝ) * (23 / 20)
        ≤ 2 * π) ∧
      (2 * π < (((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d).ncard : ℝ) * (19 / 10) +
        ((((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 4) d).ncard +
          ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n ≥ 5) d).ncard : ℕ) : ℝ) * π) ∧
      ((hypermapOfFan V (ESTD V)).node d).ncard =
        ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d).ncard +
          ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 4) d).ncard +
          ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n ≥ 5) d).ncard := by
  have hfan := CONTRAVENING_FAN h
  have hfs := CONTRAVENING_IMP_FULLY_SURROUNDED h
  have f3 := Hypermap.nodeDarts_finite (hypermapOfFan V (ESTD V)) hd (fun n => n = 3)
  have f4 := Hypermap.nodeDarts_finite (hypermapOfFan V (ESTD V)) hd (fun n => n = 4)
  have f5 := Hypermap.nodeDarts_finite (hypermapOfFan V (ESTD V)) hd (fun n => n ≥ 5)
  have hsum := Hypermap.sum_split _ hd (node_face_ge h hd) (fun y => azimDart V (ESTD V) y)
  have hang : ∑ᶠ y ∈ (hypermapOfFan V (ESTD V)).node d, azimDart V (ESTD V) y = 2 * π :=
    node_azim_sum hfan hfs ⟨d, hd, rfl⟩
  rw [hang] at hsum
  have hone := Hypermap.sum_split _ hd (node_face_ge h hd) (fun _ => (1 : ℝ))
  rw [finsum_one (Hypermap.node_finite _ hd), finsum_one f3, finsum_one f4, finsum_one f5] at hone
  have hmem : ∀ {P : ℕ → Prop} {y : Space × Space},
      y ∈ (hypermapOfFan V (ESTD V)).nodeDarts P d → y ∈ (hypermapOfFan V (ESTD V)).dart :=
    fun hy => Hypermap.node_subset _ hd hy.1
  -- the bounds of the angle of each dart
  have t_lo : ∀ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d,
      213 / 250 ≤ azimDart V (ESTD V) y := fun y hy => (tri_dart_bound h i1 (hmem hy) hy.2).le
  have t_hi : ∀ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d,
      azimDart V (ESTD V) y ≤ 1893 / 1000 := by
    intro y hy
    obtain ⟨y1, y2, y3, y4, y5, y6, e, b1, b2, b3, b4, b5, b6⟩ := tri_dart_std h (hmem hy) hy.2
    have key := i2 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.dart_std3, Flyspeck.ineq] at key
    have := key b1 b2 b3 b4 b5 b6
    rw [e]
    linarith
  have q_lo : ∀ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 4) d,
      23 / 20 ≤ azimDart V (ESTD V) y := by
    intro y hy
    have h4 : ((hypermapOfFan V (ESTD V)).face y).ncard = 4 := hy.2
    exact (big_dart_bound h i3 (hmem hy) (by omega)).le
  have r_lo : ∀ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts (fun n => n ≥ 5) d,
      23 / 20 ≤ azimDart V (ESTD V) y := by
    intro y hy
    have h5 : ((hypermapOfFan V (ESTD V)).face y).ncard ≥ 5 := hy.2
    exact (big_dart_bound h i3 (hmem hy) (by omega)).le
  have hpi : ∀ {P : ℕ → Prop}, ∀ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts P d,
      azimDart V (ESTD V) y < π := by
    intro P y hy
    have hyD := hmem hy
    rw [(fan_elms hfan).1] at hyD
    exact dart_azim_lt_pi hfan hfs hyD
  have l3 := card_le_finsum f3 t_lo
  have l4 := card_le_finsum f4 q_lo
  have l5 := card_le_finsum f5 r_lo
  have u3 := finsum_le_card f3 t_hi
  have u4 := finsum_le_card f4 fun y hy => (hpi y hy).le
  have u5 := finsum_le_card f5 fun y hy => (hpi y hy).le
  have s4 := finsum_lt_card f4 fun y hy => hpi y hy
  have s5 := finsum_lt_card f5 fun y hy => hpi y hy
  have hpos : (1 : ℝ) ≤ ((hypermapOfFan V (ESTD V)).node d).ncard := by
    have : 0 < ((hypermapOfFan V (ESTD V)).node d).ncard :=
      (ncard_pos (Hypermap.node_finite _ hd)).2 ⟨d, ⟨0, le_rfl, rfl⟩⟩
    exact_mod_cast this
  have n3 : (0 : ℝ) ≤ ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d).ncard :=
    Nat.cast_nonneg _
  refine ⟨?_, ?_, by exact_mod_cast hone⟩
  · push_cast
    linarith
  · push_cast
    by_cases hp : (((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d).ncard : ℝ) = 0
    · rcases s4 with s4 | s4 <;> rcases s5 with s5 | s5 <;> linarith
    · have : (0 : ℝ) < ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d).ncard :=
        lt_of_le_of_ne n3 (Ne.symm hp)
      linarith

/-- `CDTETAT`. -/
theorem CDTETAT (h : contravening V) (i1 : Flyspeck.r_5735387903)
    (i2 : Flyspeck.r_5490182221) (i3 : Flyspeck.r_2570626711) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) :
    (((hypermapOfFan V (ESTD V)).setOfTrianglesMeetingNode d).ncard,
      ((hypermapOfFan V (ESTD V)).setOfQuadrilateralsMeetingNode d).ncard +
        ((hypermapOfFan V (ESTD V)).setOfExceptionalMeetingNode d).ncard) ∈
      ({(0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (3, 1),
        (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0), (6, 1), (7, 0)} :
          Set (ℕ × ℕ)) := by
  obtain ⟨e3, e4, e5⟩ := type_card h hd
  obtain ⟨a, b, -⟩ := node_ineqs h i1 i2 i3 hd
  rw [e3, e4, e5]
  exact CDTETAT_lemma1 a b

/-- `SZIPOAS`: `tame_11b`. -/
theorem SZIPOAS (h : contravening V) (i1 : Flyspeck.r_5735387903)
    (i2 : Flyspeck.r_5490182221) (i3 : Flyspeck.r_2570626711) :
    (hypermapOfFan V (ESTD V)).Tame11b := by
  intro d hd
  obtain ⟨a, b, c⟩ := node_ineqs h i1 i2 i3 hd
  have hm := CDTETAT_lemma1 a b
  rw [c]
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hm
  omega

/-- `MQMSMAB`, from what is proved in later files: `tame_12o`, and that `tauVEF` satisfies `adm_2` and
`adm_3`. -/
theorem tame_of_gaps5 (h : contravening V) (hmain : lpMainEstimate)
    (i1 : Flyspeck.r_5735387903) (i2 : Flyspeck.r_5490182221) (i3 : Flyspeck.r_2570626711)
    (h12 : (hypermapOfFan V (ESTD V)).Tame12o)
    (hadm2 : (hypermapOfFan V (ESTD V)).Adm2 (tauVEF V (ESTD V)))
    (hadm3 : (hypermapOfFan V (ESTD V)).Adm3 (tauVEF V (ESTD V))) :
    (hypermapOfFan V (ESTD V)).TamePlanarHypermap :=
  tame_of_gaps4 h hmain (SZIPOAS h i1 i2 i3) h12 hadm2 hadm3

end Kepler.Sample
