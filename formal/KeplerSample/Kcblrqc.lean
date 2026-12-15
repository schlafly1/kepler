/-
Sample port: Flyspeck's `KCBLRQC` (`tame/ssreflect/KCBLRQC-compiled.hl`): for a contravening
packing, `tauVEF` satisfies `adm_2`.

* `kcblrqc_arith`: the twenty linear programs of the table `lp_data`, for the node types without
  exceptional faces;
* `KCBLRQC`: at a node, there is an exceptional face or the sum of `tauVEF` over the faces that
  meet the node is at least `b_tame p q`;
* `adm2`: `adm_2`;
* `tame_of_gaps6`: `MQMSMAB` from what is not yet proved, `tame_12o` and `adm_3`.

The hypotheses are `lpMainEstimate`, the nonlinear inequalities `kcblrqc_ineq_def`, and the
conclusions of the two lemmas of `local/lp_details.hl` that are not proved (see `QIneq.lean`).
-/
import KeplerSample.QIneq
import KeplerSample.Case50
import KeplerSample.TauSum

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space}

/-- The linear programs of `lp_data` for the node types `(p, q, 0)`. -/
theorem kcblrqc_arith {p q : ℕ} {a3 a4 t3 t4 S : ℝ}
    (hm : (p, q) ∈ ({(0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3),
      (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0), (6, 1), (7, 0)} :
        Set (ℕ × ℕ)))
    (hsum : (p : ℝ) * t3 + q * t4 = S) (hang : (p : ℝ) * a3 + q * a4 = 2 * π)
    (P1 : p ≠ 0 → 77 / 100 ≤ t3 + 313 / 500 * a3)
    (P2 : p ≠ 0 → -(8 / 25) ≤ t3 - 259 / 1000 * a3)
    (P3 : p ≠ 0 → -(181 / 250) ≤ t3 - 507 / 1000 * a3)
    (Apl : p ≠ 0 → 213 / 250 ≤ a3) (Aph : a3 ≤ 19 / 10) (Tp : 0 ≤ t3)
    (Q3 : q ≠ 0 → 1433 / 1000 ≤ t4 + 7573 / 10000 * a4)
    (Q4 : q ≠ 0 → -(777 / 1000) ≤ t4 - 453 / 1000 * a4)
    (Aql : q ≠ 0 → 23 / 20 ≤ a4) (Aqh : a4 ≤ π) (Tq : q ≠ 0 → 206 / 1000 ≤ t4)
    (C50 : p = 5 → q = 0 → 1 / 25 ≤ 5 * t3) : bTame p q ≤ S := by
  have hlo := pi_gt_d6
  have hhi := pi_lt_d6
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    try (have p1 := P1 (by decide))
    try (have p2 := P2 (by decide))
    try (have p3 := P3 (by decide))
    try (have apl := Apl (by decide))
    try (have q3 := Q3 (by decide))
    try (have q4 := Q4 (by decide))
    try (have aql := Aql (by decide))
    try (have tq := Tq (by decide))
    try (have c50 := C50 rfl rfl)
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add,
      add_zero] at hsum hang
    norm_num [bTame, tgt]
    linarith

/-- `KCBLRQC`. -/
theorem KCBLRQC (h : contravening V) (hmain : lpMainEstimate)
    (ineqs : Flyspeck.P_kcblrqc_ineq_def) (hq3 : quad_4240815464_a_concl)
    (hq4 : quad_3862621143_revised_concl) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) :
    ((hypermapOfFan V (ESTD V)).setOfExceptionalMeetingNode d).ncard > 0 ∨
      ∑ᶠ f ∈ (hypermapOfFan V (ESTD V)).setOfFaceMeetingNode d, tauVEF V (ESTD V) f ≥
        bTame ((hypermapOfFan V (ESTD V)).setOfTrianglesMeetingNode d).ncard
          ((hypermapOfFan V (ESTD V)).setOfQuadrilateralsMeetingNode d).ncard := by
  by_cases hr : ((hypermapOfFan V (ESTD V)).setOfExceptionalMeetingNode d).ncard = 0
  swap
  · exact Or.inl (Nat.pos_of_ne_zero hr)
  right
  have hm := CDTETAT h ineqs.i5735387903 ineqs.i5490182221 ineqs.i2570626711 hd
  have hsum := tausum_eq h hd
  have hang := anglesum h hd
  rw [hr] at hm hsum hang
  simp only [Nat.cast_zero, zero_mul, add_zero] at hm hsum hang
  refine kcblrqc_arith hm hsum hang
    (fun hp => p1_ineq h ineqs.i3296257235 hd hp)
    (fun hp => p2_ineq h ineqs.i8519146937 hd hp)
    (fun hp => p3_ineq h ineqs.i4667071578 hd hp)
    (fun hp => azimp_lo h ineqs.i5735387903 hd hp)
    (azimp_hi h ineqs.i5490182221 hd) (taup_lo h hmain hd)
    (fun hq => q3_ineq h hmain ineqs.i3287695934 hq3 hd hq)
    (fun hq => q4_ineq h hmain ineqs.i3862621143_side hq4 hd hq)
    (fun hq => azimq_lo h ineqs.i2570626711 hd hq) (azimq_hi h hd)
    (fun hq => tauq_lo h hmain hd hq)
    (fun hp hq => case50_ineq h hmain ineqs.i4652969746_1 ineqs.i4652969746_2 hd (by
      unfold Hypermap.typeOfNode
      rw [hp, hq, hr]))

/-- `adm_2` for `tauVEF`. -/
theorem adm2 (h : contravening V) (hmain : lpMainEstimate)
    (ineqs : Flyspeck.P_kcblrqc_ineq_def) (hq3 : quad_4240815464_a_concl)
    (hq4 : quad_3862621143_revised_concl) :
    (hypermapOfFan V (ESTD V)).Adm2 (tauVEF V (ESTD V)) := by
  rintro x ⟨hx, hr⟩
  rcases KCBLRQC h hmain ineqs hq3 hq4 hx with h' | h'
  · omega
  · exact h'

/-- `MQMSMAB`, from what is not yet proved: `tame_12o`, and that `tauVEF` satisfies `adm_3`. -/
theorem tame_of_gaps6 (h : contravening V) (hmain : lpMainEstimate)
    (ineqs : Flyspeck.P_kcblrqc_ineq_def) (hq3 : quad_4240815464_a_concl)
    (hq4 : quad_3862621143_revised_concl)
    (h12 : (hypermapOfFan V (ESTD V)).Tame12o)
    (hadm3 : (hypermapOfFan V (ESTD V)).Adm3 (tauVEF V (ESTD V))) :
    (hypermapOfFan V (ESTD V)).TamePlanarHypermap :=
  tame_of_gaps5 h hmain ineqs.i5735387903 ineqs.i5490182221 ineqs.i2570626711 h12
    (adm2 h hmain ineqs hq3 hq4) hadm3

end Kepler.Sample
