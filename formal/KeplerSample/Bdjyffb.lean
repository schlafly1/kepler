/-
Sample port: Flyspeck's `BDJYFFB1` and `BDJYFFB2` (`tame/ssreflect/KCBLRQC-compiled.hl`), and
`MQMSMAB` (`tame/ssreflect/MQMSMAB-compiled.hl`).

* `bdj_arith`: the linear programs of the table `lp_data` for the node types `(3, 0, 3)`,
  `(3, 1, 2)`, `(3, 2, 1)`, `(4, 0, 2)`, `(4, 1, 1)` and `(6, 0, 1)`, which do not exist;
* `BDJYFFB1`: `tame_12o`, a node of an exceptional face has at most six darts, and if it has six
  darts then its type is `(5, 0, 1)`;
* `BDJYFFB2`: `adm_3`, at a node of type `(5, 0, 1)` the sum of `tauVEF` over the triangles is at
  least `0.63`;
* `MQMSMAB`: the hypermap of a contravening packing is a tame planar hypermap.

The hypotheses are `lpMainEstimate`, the nonlinear inequalities `kcblrqc_ineq_def`, and for
`MQMSMAB` also `quad_3862621143_revised_concl`, the conclusion of a lemma of
`local/lp_details.hl` that is not proved (see `QIneq.lean`).
-/
import KeplerSample.Kcblrqc

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space}

/-- The node types with an exceptional face: the linear programs of `lp_data` that have no
solution. -/
theorem bdj_arith {p q r : ℕ} {a3 a4 a5 t3 t4 t5 : ℝ}
    (hm : (p, q + r) ∈ ({(0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3),
      (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0), (6, 1), (7, 0)} :
        Set (ℕ × ℕ))) (hr : 1 ≤ r)
    (hsum : (p : ℝ) * t3 + q * t4 + r * t5 ≤ 1541 / 1000)
    (hang : (p : ℝ) * a3 + q * a4 + r * a5 = 2 * π)
    (P1 : p ≠ 0 → 77 / 100 ≤ t3 + 313 / 500 * a3) (Apl : p ≠ 0 → 213 / 250 ≤ a3)
    (Q3 : q ≠ 0 → 1433 / 1000 ≤ t4 + 7573 / 10000 * a4) (Tq : q ≠ 0 → 206 / 1000 ≤ t4)
    (Aqh : a4 ≤ π) (Arl : 23 / 20 ≤ a5) (Tr : 4819 / 10000 ≤ t5) :
    p + q + r ≤ 6 ∧ (p + q + r = 6 → p = 5 ∧ q = 0 ∧ r = 1) := by
  have hlo := pi_gt_d6
  have hhi := pi_lt_d6
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ |
    ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ |
    ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩ | ⟨rfl, hqr⟩
  all_goals
    first
    | omega
    | (have hq5 : q ≤ 5 := by omega
       have hr5 : r ≤ 5 := by omega
       interval_cases r <;> interval_cases q <;>
        first
        | omega
        | (exfalso
           try (have p1 := P1 (by decide))
           try (have apl := Apl (by decide))
           try (have q3 := Q3 (by decide))
           try (have tq := Tq (by decide))
           simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add,
             add_zero] at hsum hang
           linarith))

/-- `BDJYFFB1`: `tame_12o`. -/
theorem BDJYFFB1 (h : contravening V) (hmain : lpMainEstimate)
    (ineqs : Flyspeck.P_kcblrqc_ineq_def) :
    (hypermapOfFan V (ESTD V)).Tame12o := by
  intro x
  have key : (hypermapOfFan V (ESTD V)).exceptionalFace x →
      ((hypermapOfFan V (ESTD V)).node x).ncard ≤ 6 ∧
        (((hypermapOfFan V (ESTD V)).node x).ncard = 6 →
          (hypermapOfFan V (ESTD V)).typeOfNode x = (5, 0, 1)) := by
    intro hex
    have hx : x ∈ (hypermapOfFan V (ESTD V)).dart := by
      by_contra hn
      have hfix := (hypermapOfFan V (ESTD V)).face_permutes.1 x hn
      have hone : (hypermapOfFan V (ESTD V)).face x = {x} := (orbit_one_point _ x).1 hfix
      unfold Hypermap.exceptionalFace at hex
      rw [hone, ncard_singleton] at hex
      omega
    obtain ⟨e3, e4, e5⟩ := type_card h hx
    obtain ⟨-, -, hc⟩ :=
      node_ineqs h ineqs.i5735387903 ineqs.i5490182221 ineqs.i2570626711 hx
    rw [← e3, ← e4, ← e5] at hc
    have hr : 1 ≤ ((hypermapOfFan V (ESTD V)).setOfExceptionalMeetingNode x).ncard := by
      rw [e5]
      exact (ncard_pos (Hypermap.nodeDarts_finite _ hx _)).2 ⟨x, ⟨0, le_rfl, rfl⟩, hex⟩
    have hr0 : ((hypermapOfFan V (ESTD V)).setOfExceptionalMeetingNode x).ncard ≠ 0 := by omega
    obtain ⟨A, B⟩ := bdj_arith
      (CDTETAT h ineqs.i5735387903 ineqs.i5490182221 ineqs.i2570626711 hx) hr
      ((tausum_eq h hx).le.trans (tausum_upper_bound h hmain hx)) (anglesum h hx)
      (fun hp => p1_ineq h ineqs.i3296257235 hx hp)
      (fun hp => azimp_lo h ineqs.i5735387903 hx hp)
      (fun hq => q3_ineq h hmain ineqs.i3287695934 (quad_4240815464_a ineqs) hx hq)
      (fun hq => tauq_lo h hmain hx hq) (azimq_hi h hx)
      (azimr_lo h ineqs.i2570626711 hx hr0) (taur_lo h hmain hx hr0)
    rw [hc]
    refine ⟨A, fun h6 => ?_⟩
    obtain ⟨a, b, c⟩ := B h6
    unfold Hypermap.typeOfNode
    rw [a, b, c]
  exact ⟨fun hh => (key hh.1).2 hh.2, fun hex => (key hex).1⟩

/-- `BDJYFFB2`: `adm_3` for `tauVEF`. -/
theorem BDJYFFB2 (h : contravening V) (ineqs : Flyspeck.P_kcblrqc_ineq_def) :
    (hypermapOfFan V (ESTD V)).Adm3 (tauVEF V (ESTD V)) := by
  rintro x ⟨hx, ht⟩
  unfold Hypermap.typeOfNode at ht
  simp only [Prod.mk.injEq] at ht
  obtain ⟨e3, e4, e5⟩ := ht
  have hset : (hypermapOfFan V (ESTD V)).setOfTrianglesMeetingNode x =
      {f | f ∈ (hypermapOfFan V (ESTD V)).setOfFaceMeetingNode x ∧ f.ncard = 3} := by
    ext f
    constructor
    · rintro ⟨y, ⟨hy, h3, hn⟩, rfl⟩
      exact ⟨⟨y, ⟨hy, hn⟩, rfl⟩, h3⟩
    · rintro ⟨⟨y, ⟨hy, hn⟩, rfl⟩, h3⟩
      exact ⟨y, ⟨hy, h3, hn⟩, rfl⟩
  have hang := anglesum h hx
  have p1 := p1_ineq h ineqs.i3296257235 hx (by rw [e3]; decide)
  have arl := azimr_lo h ineqs.i2570626711 hx (by rw [e5]; decide)
  have hT : aTame = 63 / 100 := by norm_num [aTame]
  rw [hset, ← tausum_triangles h hx, hT]
  rw [e3, e4, e5] at hang
  rw [e3]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero] at hang ⊢
  linarith [pi_lt_d6]

/-- `MQMSMAB`: the hypermap of a contravening packing is a tame planar hypermap.  The statement
`MQMSMAB_concl` has the hypotheses `kcblrqc_ineq_def` and `lp_main_estimate`; the conclusion of
`quad_3862621143_revised` of `local/lp_details.hl` is a hypothesis that is not proved. -/
theorem MQMSMAB (hq4 : quad_3862621143_revised_concl) :
    MQMSMAB_concl := fun ineqs hmain _ h =>
  tame_of_gaps6 h hmain ineqs hq4 (BDJYFFB1 h hmain ineqs) (BDJYFFB2 h ineqs)

end Kepler.Sample
