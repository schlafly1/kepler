/-
Sample port, stage 30 of `linear_programming_results`: the angle of a dart with a long
opposite edge (`formal_lp/hypermap/ineqs/lp_ineqs_proofs2.vhl`, sections `Ineq104` to
`Ineq106`).

* `ineq104`, `ineq104_std` (the inequality `9995621667`);
* `ineq105`, `ineq105_std` (the inequality `9414951439`);
* `ineq106`, `ineq106_std` (the inequality `3020140039`).

Flyspeck states `ineq104` for a face with four darts, which is not used.
-/
import KeplerSample.LpApex

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)} {d : Space × Space}

/-- `ineq104`. -/
theorem ineq104 (i : Flyspeck.r_9995621667) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (b4 : 3 ≤ y4'Fan V E d)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100) :
    azimDart V E d - 209 / 100 +
      578 / 1000 * (y2Fan d + y3Fan V E d + y5Fan V E d + y6Fan d - 8) -
      54 / 100 * (y1Fan d - 2) ≥ 0 := by
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  obtain ⟨c1, c2, c3⟩ := apex_bounds3 h hd
  have key := i (y1Fan d) (y2Fan d) (y3Fan V E d) (3) (y5Fan V E d) (y6Fan d)
  simp only [Flyspeck.ineq, Flyspeck.dart4_diag3] at key
  have q := key c1 c2 c3 ⟨le_refl _, le_refl _⟩ ⟨y5_lo h hd, b5.trans k⟩ ⟨y6_lo h hd, b6.trans k⟩
  have mono := apex_mono h hd (a := 3) ⟨by norm_num, le_refl _⟩ b4
    (b5.trans (by norm_num)) (b6.trans (by norm_num))
  linarith

/-- `ineq104_std`. -/
theorem ineq104_std (i : Flyspeck.r_9995621667) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V)
    (b4 : 3 ≤ y4'Fan V (ESTD V) d) :
    azimDart V (ESTD V) d - 209 / 100 +
      578 / 1000 * (y2Fan d + y3Fan V (ESTD V) d + y5Fan V (ESTD V) d + y6Fan d - 8) -
      54 / 100 * (y1Fan d - 2) ≥ 0 :=
  ineq104 i h hd b4 (y5_hi_std h hd) (y6_hi_std h hd)

/-- `ineq105`. -/
theorem ineq105 (i : Flyspeck.r_9414951439) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (b4 : Flyspeck.sqrt8 ≤ y4'Fan V E d)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100) :
    azimDart V E d - 191 / 100 +
      458 / 1000 * (y2Fan d + y3Fan V E d + y5Fan V E d + y6Fan d - 8) -
      342 / 1000 * (y1Fan d - 2) ≥ 0 := by
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  obtain ⟨c1, c2, c3⟩ := apex_bounds3 h hd
  have key := i (y1Fan d) (y2Fan d) (y3Fan V E d) (Flyspeck.sqrt8) (y5Fan V E d) (y6Fan d)
  simp only [Flyspeck.ineq, Flyspeck.dartY] at key
  have q := key c1 c2 c3 ⟨le_refl _, le_refl _⟩ ⟨y5_lo h hd, b5.trans k⟩ ⟨y6_lo h hd, b6.trans k⟩
  have mono := apex_mono h hd (a := Flyspeck.sqrt8) ⟨by linarith [sqrt8_lo], sqrt8_le_three⟩ b4
    (b5.trans (by norm_num)) (b6.trans (by norm_num))
  linarith

/-- `ineq105_std`. -/
theorem ineq105_std (i : Flyspeck.r_9414951439) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V)
    (b4 : Flyspeck.sqrt8 ≤ y4'Fan V (ESTD V) d) :
    azimDart V (ESTD V) d - 191 / 100 +
      458 / 1000 * (y2Fan d + y3Fan V (ESTD V) d + y5Fan V (ESTD V) d + y6Fan d - 8) -
      342 / 1000 * (y1Fan d - 2) ≥ 0 :=
  ineq105 i h hd b4 (y5_hi_std h hd) (y6_hi_std h hd)

/-- `ineq106`. -/
theorem ineq106 (i : Flyspeck.r_3020140039) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face d).ncard)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100) :
    azimDart V E d - 1629 / 1000 +
      402 / 1000 * (y2Fan d + y3Fan V E d + y5Fan V E d + y6Fan d - 8) -
      315 / 1000 * (y1Fan d - 2) ≥ 0 := by
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  obtain ⟨c1, c2, c3⟩ := apex_bounds3 h hd
  have key := i (y1Fan d) (y2Fan d) (y3Fan V E d) (63 / 25) (y5Fan V E d) (y6Fan d)
  simp only [Flyspeck.ineq, Flyspeck.dartX] at key
  have q := key c1 c2 c3 ⟨le_refl _, le_refl _⟩ ⟨y5_lo h hd, b5.trans k⟩ ⟨y6_lo h hd, b6.trans k⟩
  have mono := apex_mono h hd (a := 63 / 25) ⟨by norm_num, by norm_num⟩ ((by norm_num : (63 : ℝ) / 25 ≤ 252 / 100).trans (y4'_lo_2h0 h hd hk))
    (b5.trans (by norm_num)) (b6.trans (by norm_num))
  linarith

/-- `ineq106_std`. -/
theorem ineq106_std (i : Flyspeck.r_3020140039) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V)
    (hk : 3 < ((hypermapOfFan V (ESTD V)).face d).ncard) :
    azimDart V (ESTD V) d - 1629 / 1000 +
      402 / 1000 * (y2Fan d + y3Fan V (ESTD V) d + y5Fan V (ESTD V) d + y6Fan d - 8) -
      315 / 1000 * (y1Fan d - 2) ≥ 0 :=
  ineq106 i h hd hk (y5_hi_std h hd) (y6_hi_std h hd)

end Kepler.Sample
