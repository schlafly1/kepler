/-
Sample port: the stable constraint systems of the reductions are systems (`is_scs_v39`;
`local/OCBICBY.hl`, `is_scs_examples`, and the lemmas `SCS_..._IS_SCS`, `STAB_..._SCS` of
`local/hexagons.hl`, `local/OTMTOTJ.hl`, ...).

One proof for each system, by the tactic `scs_is`; made by a script.
-/
import KeplerSample.ArrowPoly

namespace Kepler.Sample
open Set Function Real

theorem isScs_6I1 : scs_6I1.IsScs := by
  unfold scs_6I1
  scs_is (∅ : Finset ℕ)

theorem isScs_5I1 : scs_5I1.IsScs := by
  unfold scs_5I1
  scs_is (∅ : Finset ℕ)

theorem isScs_4I1 : scs_4I1.IsScs := by
  unfold scs_4I1
  scs_is (∅ : Finset ℕ)

theorem isScs_5I2 : scs_5I2.IsScs := by
  unfold scs_5I2
  scs_is (∅ : Finset ℕ)

theorem isScs_4I2 : scs_4I2.IsScs := by
  unfold scs_4I2
  scs_is (∅ : Finset ℕ)

theorem isScs_5I3 : scs_5I3.IsScs := by
  unfold scs_5I3
  scs_is ({0} : Finset ℕ)

theorem isScs_4I3 : scs_4I3.IsScs := by
  unfold scs_4I3
  scs_is ({0} : Finset ℕ)

theorem isScs_6T1 : scs_6T1.IsScs := by
  unfold scs_6T1
  scs_is (∅ : Finset ℕ)

theorem isScs_5T1 : scs_5T1.IsScs := by
  unfold scs_5T1
  scs_is (∅ : Finset ℕ)

theorem isScs_4T1 : scs_4T1.IsScs := by
  unfold scs_4T1
  scs_is (∅ : Finset ℕ)

theorem isScs_4T2 : scs_4T2.IsScs := by
  unfold scs_4T2
  scs_is (∅ : Finset ℕ)

theorem isScs_4T3 : scs_4T3.IsScs := by
  unfold scs_4T3
  scs_is ({0} : Finset ℕ)

theorem isScs_4T4 : scs_4T4.IsScs := by
  unfold scs_4T4
  scs_is ({0} : Finset ℕ)

theorem isScs_4T5 : scs_4T5.IsScs := by
  unfold scs_4T5
  scs_is ({0} : Finset ℕ)

theorem isScs_3T3 : scs_3T3.IsScs := by
  unfold scs_3T3
  scs_is ({0, 1, 2} : Finset ℕ)

theorem isScs_3T4 : scs_3T4.IsScs := by
  unfold scs_3T4
  scs_is ({1, 2} : Finset ℕ)

theorem isScs_3T6 : scs_3T6.IsScs := by
  unfold scs_3T6
  scs_is ({0, 1} : Finset ℕ)

theorem isScs_3T7 : scs_3T7.IsScs := by
  unfold scs_3T7
  scs_is ({0, 2} : Finset ℕ)

theorem isScs_5M1 : scs_5M1.IsScs := by
  unfold scs_5M1
  scs_is ({0} : Finset ℕ)

theorem isScs_5M2 : scs_5M2.IsScs := by
  unfold scs_5M2
  scs_is ({0} : Finset ℕ)

theorem isScs_4M2 : scs_4M2.IsScs := by
  unfold scs_4M2
  scs_is ({0} : Finset ℕ)

theorem isScs_4M3 : scs_4M3.IsScs := by
  unfold scs_4M3
  scs_is ({0} : Finset ℕ)

theorem isScs_4M4 : scs_4M4.IsScs := by
  unfold scs_4M4
  scs_is ({0, 1} : Finset ℕ)

theorem isScs_4M5 : scs_4M5.IsScs := by
  unfold scs_4M5
  scs_is ({0, 2} : Finset ℕ)

theorem isScs_4M6 : scs_4M6.IsScs := by
  unfold scs_4M6
  scs_is ({0} : Finset ℕ)

theorem isScs_4M7 : scs_4M7.IsScs := by
  unfold scs_4M7
  scs_is ({0, 1} : Finset ℕ)

theorem isScs_4M8 : scs_4M8.IsScs := by
  unfold scs_4M8
  scs_is ({0, 2} : Finset ℕ)

theorem isScs_stab_6I1_02 : (scsStabDiag scs_6I1 0 2).IsScs := by
  rw [stab_eq]
  unfold scs_6I1 mkUnadorned
  show (mkUnadorned _ _ _ _).IsScs
  scs_is (∅ : Finset ℕ)

theorem isScs_stab_6I1_03 : (scsStabDiag scs_6I1 0 3).IsScs := by
  rw [stab_eq]
  unfold scs_6I1 mkUnadorned
  show (mkUnadorned _ _ _ _).IsScs
  scs_is (∅ : Finset ℕ)

theorem isScs_stab_5I1_02 : (scsStabDiag scs_5I1 0 2).IsScs := by
  rw [stab_eq]
  unfold scs_5I1 mkUnadorned
  show (mkUnadorned _ _ _ _).IsScs
  scs_is (∅ : Finset ℕ)

theorem isScs_stab_5I2_02 : (scsStabDiag scs_5I2 0 2).IsScs := by
  rw [stab_eq]
  unfold scs_5I2 mkUnadorned
  show (mkUnadorned _ _ _ _).IsScs
  scs_is (∅ : Finset ℕ)

theorem isScs_stab_5M1_02 : (scsStabDiag scs_5M1 0 2).IsScs := by
  rw [stab_eq]
  unfold scs_5M1 mkUnadorned
  show (mkUnadorned _ _ _ _).IsScs
  scs_is ({0} : Finset ℕ)

theorem isScs_stab_5M1_03 : (scsStabDiag scs_5M1 0 3).IsScs := by
  rw [stab_eq]
  unfold scs_5M1 mkUnadorned
  show (mkUnadorned _ _ _ _).IsScs
  scs_is ({0} : Finset ℕ)

theorem isScs_stab_5M1_24 : (scsStabDiag scs_5M1 2 4).IsScs := by
  rw [stab_eq]
  unfold scs_5M1 mkUnadorned
  show (mkUnadorned _ _ _ _).IsScs
  scs_is ({0} : Finset ℕ)

theorem isScs_stab_4I1_02 : (scsStabDiag scs_4I1 0 2).IsScs := by
  rw [stab_eq]
  unfold scs_4I1 mkUnadorned
  show (mkUnadorned _ _ _ _).IsScs
  scs_is (∅ : Finset ℕ)

end Kepler.Sample
