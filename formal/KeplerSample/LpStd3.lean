/-
Sample port, stage 28 of `linear_programming_results`: the faces with three darts
(`formal_lp/hypermap/ineqs/lp_ineqs_proofs2.vhl`, sections `Std3_small` and `Std3_big`).

* `y3_lo`, `y3_hi`, `y4_lo`, `y5_lo`, `y6_lo`, `y4_hi_std`, `y5_hi_std`, `y6_hi_std`;
* `extra_ineqs_std3_small`, `extra_ineq_std3_big`;
* `ineq77`, `ineq77_std` (the inequality `8611785756`);
* `ineq89`, `ineq89_std` (the inequality `6224332984`);
* `ineq90`, `ineq90_std` (the inequality `7761782916`).
-/
import KeplerSample.LpYapex

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)} {d : Space × Space}

/-! ### Bounds of the edges -/

/-- `y3_lo`. -/
theorem y3_lo (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : 2 ≤ y3Fan V E d :=
  y1_lo h (fInvFan_mem h.1 h.2.1 hd)

/-- `y3_hi`. -/
theorem y3_hi (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : y3Fan V E d ≤ 252 / 100 :=
  y1_hi h (fInvFan_mem h.1 h.2.1 hd)

/-- `y4_lo`. -/
theorem y4_lo (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : 2 ≤ y4Fan V E d :=
  ye_lo h (fFan_mem h.1 hd)

/-- `y5_lo`. -/
theorem y5_lo (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : 2 ≤ y5Fan V E d :=
  ye_lo h (fInvFan_mem h.1 h.2.1 hd)

/-- `y6_lo`. -/
theorem y6_lo (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : 2 ≤ y6Fan d :=
  ye_lo h hd

/-- `y4_hi_std2`. -/
theorem y4_hi_std (h : lpFan V (ESTD V)) (hd : d ∈ dartsOfHyp (ESTD V) V) :
    y4Fan V (ESTD V) d ≤ 252 / 100 :=
  ye_hi_std h (fFan_mem h.1 hd)

/-- `y5_hi_std2`. -/
theorem y5_hi_std (h : lpFan V (ESTD V)) (hd : d ∈ dartsOfHyp (ESTD V) V) :
    y5Fan V (ESTD V) d ≤ 252 / 100 :=
  ye_hi_std h (fInvFan_mem h.1 h.2.1 hd)

/-- `y6_hi_std2`. -/
theorem y6_hi_std (h : lpFan V (ESTD V)) (hd : d ∈ dartsOfHyp (ESTD V) V) :
    y6Fan d ≤ 252 / 100 :=
  ye_hi_std h hd

/-! ### Small and big faces -/

/-- `extra_ineqs_std3_small`. -/
theorem extra_ineqs_std3_small (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (hs : y4Fan V E d + y5Fan V E d + y6Fan d ≤ 625 / 100) :
    y4Fan V E d ≤ 225 / 100 ∧ y5Fan V E d ≤ 225 / 100 ∧ y6Fan d ≤ 225 / 100 := by
  have l4 := y4_lo h hd
  have l5 := y5_lo h hd
  have l6 := y6_lo h hd
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `extra_ineq_std3_big`. -/
theorem extra_ineq_std3_big (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (hb : 225 / 100 ≤ y6Fan d) : 625 / 100 ≤ y4Fan V E d + y5Fan V E d + y6Fan d := by
  have l4 := y4_lo h hd
  have l5 := y5_lo h hd
  linarith

/-! ### The inequality `8611785756` -/

/-- `ineq77`. -/
theorem ineq77 (i : Flyspeck.r_8611785756) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3)
    (b1 : y1Fan d ≤ 218 / 100) (b2 : y2Fan d ≤ 218 / 100) (b3 : y3Fan V E d ≤ 218 / 100)
    (b4 : y4Fan V E d ≤ 252 / 100) (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100)
    (hs : 625 / 100 ≤ y4Fan V E d + y5Fan V E d + y6Fan d) :
    solFan V E ((hypermapOfFan V E).face d) - 589 / 1000 +
      24 / 100 * (y1Fan d + y2Fan d + y3Fan V E d - 6) -
      16 / 100 * (y4Fan V E d + y5Fan V E d + y6Fan d - 625 / 100) ≥ 0 := by
  rw [dart3_sol_fan_eq_sol h hd h3]
  have key := i (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d) (y5Fan V E d) (y6Fan d)
  simp only [Flyspeck.ineq, Flyspeck.dart_std3_big_200_218] at key
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  have k' : (218 : ℝ) / 100 ≤ 109 / 50 := by norm_num
  rcases key ⟨y1_lo h hd, b1.trans k'⟩ ⟨y2_lo h hd, b2.trans k'⟩ ⟨y3_lo h hd, b3.trans k'⟩
    ⟨y4_lo h hd, b4.trans k⟩ ⟨y5_lo h hd, b5.trans k⟩ ⟨y6_lo h hd, b6.trans k⟩ with q | q
  · linarith
  · linarith

/-- `ineq77_std`. -/
theorem ineq77_std (i : Flyspeck.r_8611785756) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h3 : ((hypermapOfFan V (ESTD V)).face d).ncard = 3)
    (b1 : y1Fan d ≤ 218 / 100) (b2 : y2Fan d ≤ 218 / 100)
    (b3 : y3Fan V (ESTD V) d ≤ 218 / 100)
    (hs : 625 / 100 ≤ y4Fan V (ESTD V) d + y5Fan V (ESTD V) d + y6Fan d) :
    solFan V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) - 589 / 1000 +
      24 / 100 * (y1Fan d + y2Fan d + y3Fan V (ESTD V) d - 6) -
      16 / 100 * (y4Fan V (ESTD V) d + y5Fan V (ESTD V) d + y6Fan d - 625 / 100) ≥ 0 :=
  ineq77 i h hd h3 b1 b2 b3 (y4_hi_std h hd) (y5_hi_std h hd) (y6_hi_std h hd) hs

/-! ### The inequality `6224332984` -/

/-- `ineq89`. -/
theorem ineq89 (i : Flyspeck.r_6224332984) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3)
    (b4 : y4Fan V E d ≤ 252 / 100) (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100)
    (hs : 625 / 100 ≤ y4Fan V E d + y5Fan V E d + y6Fan d) :
    solFan V E ((hypermapOfFan V E).face d) - 589 / 1000 +
      39 / 100 * (y1Fan d + y2Fan d + y3Fan V E d - 6) -
      235 / 1000 * (y4Fan V E d + y5Fan V E d + y6Fan d - 625 / 100) ≥ 0 := by
  rw [dart3_sol_fan_eq_sol h hd h3]
  have key := i (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d) (y5Fan V E d) (y6Fan d)
  simp only [Flyspeck.ineq, Flyspeck.dart_std3_big, Flyspeck.dart_std3] at key
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  rcases key ⟨y1_lo h hd, (y1_hi h hd).trans k⟩ ⟨y2_lo h hd, (y2_hi h hd).trans k⟩
    ⟨y3_lo h hd, (y3_hi h hd).trans k⟩ ⟨y4_lo h hd, b4.trans k⟩ ⟨y5_lo h hd, b5.trans k⟩
    ⟨y6_lo h hd, b6.trans k⟩ with q | q
  · linarith
  · linarith

/-- `ineq89_std`. -/
theorem ineq89_std (i : Flyspeck.r_6224332984) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h3 : ((hypermapOfFan V (ESTD V)).face d).ncard = 3)
    (hs : 625 / 100 ≤ y4Fan V (ESTD V) d + y5Fan V (ESTD V) d + y6Fan d) :
    solFan V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) - 589 / 1000 +
      39 / 100 * (y1Fan d + y2Fan d + y3Fan V (ESTD V) d - 6) -
      235 / 1000 * (y4Fan V (ESTD V) d + y5Fan V (ESTD V) d + y6Fan d - 625 / 100) ≥ 0 :=
  ineq89 i h hd h3 (y4_hi_std h hd) (y5_hi_std h hd) (y6_hi_std h hd) hs

/-! ### The inequality `7761782916` -/

/-- `ineq90`. -/
theorem ineq90 (i : Flyspeck.r_7761782916) (h : lpFan V E) (ht : lpTau V E)
    (hd : d ∈ dartsOfHyp E V) (h3 : ((hypermapOfFan V E).face d).ncard = 3)
    (b4 : y4Fan V E d ≤ 252 / 100) (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100)
    (hs : 625 / 100 ≤ y4Fan V E d + y5Fan V E d + y6Fan d) :
    tauFan V E ((hypermapOfFan V E).face d) - 5 / 100 -
      137 / 1000 * (y1Fan d + y2Fan d + y3Fan V E d - 6) -
      17 / 100 * (y4Fan V E d + y5Fan V E d + y6Fan d - 625 / 100) ≥ 0 := by
  rw [dart3_tau_fan_eq_taum h ht hd h3]
  have key := i (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d) (y5Fan V E d) (y6Fan d)
  simp only [Flyspeck.ineq, Flyspeck.dart_std3_big, Flyspeck.dart_std3] at key
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  rcases key ⟨y1_lo h hd, (y1_hi h hd).trans k⟩ ⟨y2_lo h hd, (y2_hi h hd).trans k⟩
    ⟨y3_lo h hd, (y3_hi h hd).trans k⟩ ⟨y4_lo h hd, b4.trans k⟩ ⟨y5_lo h hd, b5.trans k⟩
    ⟨y6_lo h hd, b6.trans k⟩ with q | q
  · linarith
  · linarith

/-- `ineq90_std`. -/
theorem ineq90_std (i : Flyspeck.r_7761782916) (h : lpFan V (ESTD V))
    (ht : lpTau V (ESTD V)) (hd : d ∈ dartsOfHyp (ESTD V) V)
    (h3 : ((hypermapOfFan V (ESTD V)).face d).ncard = 3)
    (hs : 625 / 100 ≤ y4Fan V (ESTD V) d + y5Fan V (ESTD V) d + y6Fan d) :
    tauFan V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) - 5 / 100 -
      137 / 1000 * (y1Fan d + y2Fan d + y3Fan V (ESTD V) d - 6) -
      17 / 100 * (y4Fan V (ESTD V) d + y5Fan V (ESTD V) d + y6Fan d - 625 / 100) ≥ 0 :=
  ineq90 i h ht hd h3 (y4_hi_std h hd) (y5_hi_std h hd) (y6_hi_std h hd) hs

end Kepler.Sample
