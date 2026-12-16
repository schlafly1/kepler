/-
Sample port: the local fan of a sequence with the closed conditions `PolyCond` is convex (the
third part of `CLOSED_SY`, `local/WJSCPRO.hl`), and `XWITCCN` (`local/XWITCCN.hl`).

* `polyCond_convex : 3 < k → PolyCond k vv →
    convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv)`.
  The angle at `vv i` is at most `π` as the node before `vv i` is on the nonnegative side of the
  edge after it; a node `z` is in the wedge at `vv i` as it is on the nonnegative side of the
  two edges at `vv i`, so the angles from the next node to `z` and from `z` to the node before
  are at most `π` and add up to the angle of the fan.
* `criterion : Criterion`.
* `XWITCCN : XWITCCN_concl`: a configuration of an initial system with `taustar < 0` gives a
  minimizer.
* `lpMainEstimate_of_arrows`, `no_contravening_arrows`: the main estimate and the chain, without
  the hypothesis `XWITCCN_concl`.

Not Flyspeck's proof.
-/
import KeplerSample.PolyLocal

namespace Kepler.Sample
open Set Function Real

/-- A point on the nonnegative side is at an angle at most `π`. -/
theorem azim_le_pi_of_triple {v b y : Space} (hb : ¬ Collinear ℝ {0, v, b})
    (hy : ¬ Collinear ℝ {0, v, y}) (h : 0 ≤ triple v b y) : azim 0 v b y ≤ π := by
  obtain ⟨c, -, hc, e⟩ := triple_eq_sin hb y
  have hc0 := hc hy
  rw [e] at h
  have hs : 0 ≤ sin (azim 0 v b y) := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg hc0 (not_le.1 hneg)
    linarith
  by_contra hgt
  have h1 : π < azim 0 v b y := not_le.1 hgt
  have h2 := azim_lt 0 v b y
  have h3 : sin (azim 0 v b y - 2 * π) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  rw [sin_sub_two_pi] at h3
  linarith

section poly
variable {vv : ℕ → Space} {k : ℕ}

/-- The local fan of a sequence with the closed conditions is convex. -/
theorem polyCond_convex (hk : 3 < k) (hP : PolyCond k vv) :
    convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) := by
  have hfan := polyCond_fan hk hP
  have hper := hP.1
  have hinj := poly_inj hP
  have h3 : 3 ≤ k := by omega
  refine ⟨polyCond_localFan hk hP, ?_⟩
  rintro _ ⟨i, rfl⟩
  show azimInFan (vv i, vv (i + 1)) (Scs.edges vv) ≤ π ∧
    Scs.nodes vv ⊆ wedgeInFanGe (vv i, vv (i + 1)) (Scs.edges vv)
  obtain ⟨n1, n2⟩ := seq_not_collinear h3 hper hinj hfan i
  have hE := EE_eq h3 hper hinj i
  have hne := next_ne h3 hinj i
  have T1 : 0 ≤ triple (vv i) (vv (i + 1)) (vv (i + (k - 1))) := hP.2.2.2.2 i (i + (k - 1))
  constructor
  · rw [azimInFan_eq h3 hper hinj hfan i]
    exact azim_le_pi_of_triple n1 n2 T1
  · rintro _ ⟨j, rfl⟩
    have hcard : 1 < (EE (vv i) (Scs.edges vv)).ncard := by
      rw [hE, ncard_pair hne]
      norm_num
    unfold wedgeInFanGe
    rw [if_pos hcard]
    show vv j ∈ wedgeGe 0 (vv i) (vv (i + 1))
      (azimCycle (EE (vv i) (Scs.edges vv)) 0 (vv i) (vv (i + 1)))
    rw [azimCycle_seq h3 hper hinj hfan i]
    refine ⟨azim_nonneg _ _ _ _, ?_⟩
    by_cases hz : Collinear ℝ {0, vv i, vv j}
    · have e0 : azim 0 (vv i) (vv (i + 1)) (vv j) = 0 := by
        unfold azim
        rw [if_pos (Or.inr hz)]
      rw [e0]
      exact azim_nonneg _ _ _ _
    · have T2 : 0 ≤ triple (vv i) (vv (i + 1)) (vv j) := hP.2.2.2.2 i j
      have T3 : 0 ≤ triple (vv i) (vv j) (vv (i + (k - 1))) := by
        have := hP.2.2.2.2 (i + (k - 1)) j
        rw [show i + (k - 1) + 1 = i + k by omega, hper i, triple_rot] at this
        exact this
      have A := azim_le_pi_of_triple n1 hz T2
      have C := azim_le_pi_of_triple hz n2 T3
      have C0 := azim_nonneg 0 (vv i) (vv j) (vv (i + (k - 1)))
      rcases azim_add n1 hz n2 with e | e
      · linarith
      · exfalso
        have B0 := azim_nonneg 0 (vv i) (vv (i + 1)) (vv (i + (k - 1)))
        have B : azim 0 (vv i) (vv (i + 1)) (vv (i + (k - 1))) = 0 := by
          have := pi_pos
          linarith
        have hw : vv (i + 1) ∈ EE (vv i) (Scs.edges vv) := by
          rw [hE]
          exact mem_insert _ _
        have hw' : vv (i + (k - 1)) ∈ EE (vv i) (Scs.edges vv) := by
          rw [hE]
          exact mem_insert_of_mem _ rfl
        exact hne ((fan_cyclicAt hfan (vv i)).2.2 _ hw _ hw' B)

end poly

/-- A sequence with the closed conditions is a convex local fan. -/
theorem criterion : Criterion := fun _ _ hk hP => polyCond_convex hk hP

/-- `XWITCCN`: a configuration of an initial system with `taustar < 0` gives a minimizer. -/
theorem XWITCCN : XWITCCN_concl := XWITCCN_of_criterion criterion

/-- The main estimate, from the reductions, the terminal systems and `LFLACKU`. -/
theorem lpMainEstimate_of_arrows (A : ScsArrows) (T : ScsTerminals) (h3 : LFLACKU_concl) :
    lpMainEstimate :=
  lpMainEstimate_of_xwitccn XWITCCN A T h3

/-- No contravening packing, with the main estimate replaced by its three hypotheses. -/
theorem no_contravening_arrows (ineqs : Flyspeck.P_kcblrqc_ineq_def) (lp : Flyspeck.P_lp_ineqs)
    (A : ScsArrows) (T : ScsTerminals) (h3 : LFLACKU_concl)
    (hclass : Tame.TameClassification) (hplane : RestrictedHypermapsArePlanegraphs)
    (hlp : LinearProgrammingResults Tame.Archive) (V : Set Space) : ¬ contravening V :=
  no_contravening_x ineqs lp XWITCCN A T h3 hclass hplane hlp V

end Kepler.Sample
