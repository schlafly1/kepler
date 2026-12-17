/-
Sample port: the reductions that need no nonlinear inequality (`local/CNICGSF.hl`,
`local/AUEAHEH.hl`, `local/OTMTOTJ.hl`).

A configuration with negative `taustar` either has its diagonals at least `3.01`, and is a
configuration of a system with larger lower bounds, or it has a diagonal at most `3.01` and is
cut along it; one of the two parts has negative `taustar` for its system, as the constants `d`
of the two systems have sum at least the constant of the polygon.

* `CNICGSF1`, ..., `CNICGSF5`: the pentagons with a stabilized diagonal.
* `AUEAHEH`: the quadrilateral with a stabilized diagonal.
* `OTMTOTJ3`, `OTMTOTJ4`: the pentagons `scs_5I3` and `scs_5M1`.
* `VQFYMZY`, `BNAWVNH`, `RAWZDIB`, `MFKLVDK`, `RYPDIXT`, `FYSSVEV`: the quadrilaterals.
-/
import KeplerSample.ArrowSlice

namespace Kepler.Sample
open Set Function Real

local notation "s8" => Flyspeck.sqrt8

theorem tri_target {S : Set Scs} {d : ℝ} {da db : List ((ℕ × ℕ) × ℝ)} {xa xb : ℝ}
    {x y z : Space} (hmem : mkUnadorned 3 d (funlist da xa 3) (funlist db xb 3) ∈ S)
    (hx : x ∈ ballAnnulus) (hy : y ∈ ballAnnulus) (hz : z ∈ ballAnnulus)
    (H : ∀ i, i < 3 → ∀ j, j < 3 →
      funlist da xa 3 i j ≤ dist (tri3 (x, y, z) i) (tri3 (x, y, z) j) ∧
      dist (tri3 (x, y, z) i) (tri3 (x, y, z) j) ≤ funlist db xb 3 i j)
    (ht : tau3 x y z < d) : ∃ t ∈ S, ∃ ww ∈ t.BBs, t.taustar ww < 0 :=
  ⟨_, hmem, tri3 (x, y, z),
    mem_BBs_tri hx hy hz (periodic2_funlist _ _ _) (periodic2_funlist _ _ _) H, by
      rw [taustar_tri]
      linarith⟩

theorem poly_target {S : Set Scs} {m : ℕ} {d : ℝ} {da db : List ((ℕ × ℕ) × ℝ)} {xa xb : ℝ}
    {w : ℕ → Space} (hmem : mkUnadorned m d (funlist da xa m) (funlist db xb m) ∈ S)
    (hm : 3 < m) (hP : PolyCond m w)
    (H : ∀ i, i < m → ∀ j, j < m →
      funlist da xa m i j ≤ dist (w i) (w j) ∧ dist (w i) (w j) ≤ funlist db xb m i j)
    (ht : tauS m w < d) : ∃ t ∈ S, ∃ ww ∈ t.BBs, t.taustar ww < 0 :=
  ⟨_, hmem, w, mem_BBs_poly hm hP (periodic2_funlist _ _ _) (periodic2_funlist _ _ _) H, by
      rw [taustar_poly hm hP]
      linarith⟩

theorem stab_target {S : Set Scs} {m : ℕ} {d : ℝ} {da db : List ((ℕ × ℕ) × ℝ)} {xa xb : ℝ}
    {p q : ℕ} {w : ℕ → Space}
    (hmem : mkUnadorned m d (funlist da xa m) (stabB m (funlist db xb m) p q) ∈ S)
    (hm : 3 < m) (hP : PolyCond m w)
    (H : ∀ i, i < m → ∀ j, j < m → funlist da xa m i j ≤ dist (w i) (w j) ∧
      dist (w i) (w j) ≤ stabB m (funlist db xb m) p q i j)
    (ht : tauS m w < d) : ∃ t ∈ S, ∃ ww ∈ t.BBs, t.taustar ww < 0 :=
  ⟨_, hmem, w, mem_BBs_poly hm hP (periodic2_funlist _ _ _)
      (periodic2_stab (periodic2_funlist _ _ _) _ _) H, by
      rw [taustar_poly hm hP]
      linarith⟩

theorem dTame4 : dTame 4 = 0.206 := by
  unfold dTame
  norm_num

theorem stab_5M1 (p q : ℕ) : scsStabDiag scs_5M1 p q = mkUnadorned 5 0.616
    (funlist [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0),
      ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5)
    (stabB 5 (funlist [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6),
      ((2, 4), 6)] (2 * h0) 5) p q) := rfl

theorem stab_4I1 (p q : ℕ) : scsStabDiag scs_4I1 p q =
    mkUnadorned 4 (dTame 4) (csAdj 4 2 (2 * h0)) (stabB 4 (csAdj 4 (2 * h0) 6) p q) := rfl

/-- The two conditions on the systems of a reduction. -/
macro "arrow_start" "[" ls:term,* "]" : tactic => `(tactic|
  (refine arrow_of_cfg ?_ ?_ ?_
   · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
     (repeat' constructorm _ ∧ _) <;> first $[| exact $ls]*
   · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
     (repeat' constructorm _ ∧ _) <;> exact Scs.basic_mk _ _ _ _))

/-- `CNICGSF1`. -/
theorem CNICGSF1 : scsArrow {scsStabDiag scs_5I1 0 2} {scs_3M1, scs_4M2} := by
  arrow_start [isScs_3M1, isScs_4M2]
  intro vv hvv hneg
  rw [stab_5I1] at hvv hneg
  have hP := poly_of_BBs (by rw [← stab_5I1]; exact isScs_stab_5I1_02) (by norm_num) hvv
  rw [taustar_poly (by norm_num) hP, dTame5] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have hS := pent_slice hP 0 (poly_nc hP 0 2 (by linarith) (by linarith))
  simp only [zero_add] at hS
  have hQ : PolyCond 4 (quad4 (vv 0) (vv 2) (vv 3) (vv 4)) :=
    quad4_poly hP (cyc_of_poly le_rfl hP) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by linarith) (by rw [dist_comm]; linarith)
  by_cases ht : tau3 (vv 0) (vv 1) (vv 2) < 0.103
  · exact tri_target (x := vv 2) (y := vv 0) (z := vv 1) (Or.inl rfl) (hP.2.1 2) (hP.2.1 0)
      (hP.2.1 1) (by bb_goal vv []) (by rw [tau3_rot]; exact ht)
  · exact poly_target (Or.inr rfl) (by norm_num) hQ (by bb_goal vv [quad4])
      (by norm_num at ht hneg ⊢; linarith)

/-- `CNICGSF2`. -/
theorem CNICGSF2 : scsArrow {scsStabDiag scs_5I2 0 2} {scs_3T1, scs_4M3} := by
  arrow_start [isScs_3T1, isScs_4M3]
  intro vv hvv hneg
  rw [stab_5I2] at hvv hneg
  have hP := poly_of_BBs (by rw [← stab_5I2]; exact isScs_stab_5I2_02) (by norm_num) hvv
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have hS := pent_slice hP 0 (poly_nc hP 0 2 (by linarith) (by linarith))
  simp only [zero_add] at hS
  have hQ : PolyCond 4 (quad4 (vv 0) (vv 2) (vv 3) (vv 4)) :=
    quad4_poly hP (cyc_of_poly le_rfl hP) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by linarith) (by rw [dist_comm]; linarith)
  by_cases ht : tau3 (vv 0) (vv 1) (vv 2) < 0.11
  · exact tri_target (x := vv 2) (y := vv 0) (z := vv 1) (Or.inl rfl) (hP.2.1 2) (hP.2.1 0)
      (hP.2.1 1) (by bb_goal vv []) (by rw [tau3_rot]; exact ht)
  · exact poly_target (Or.inr rfl) (by norm_num) hQ (by bb_goal vv [quad4]) (by linarith)

/-- `CNICGSF3`. -/
theorem CNICGSF3 : scsArrow {scsStabDiag scs_5M1 0 2} {scs_3T4, scs_4M2} := by
  arrow_start [isScs_3T4, isScs_4M2]
  intro vv hvv hneg
  rw [stab_5M1] at hvv hneg
  have hP := poly_of_BBs (by rw [← stab_5M1]; exact isScs_stab_5M1_02) (by norm_num) hvv
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have hS := pent_slice hP 0 (poly_nc hP 0 2 (by linarith) (by linarith))
  simp only [zero_add] at hS
  have hQ : PolyCond 4 (quad4 (vv 0) (vv 2) (vv 3) (vv 4)) :=
    quad4_poly hP (cyc_of_poly le_rfl hP) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by linarith) (by rw [dist_comm]; linarith)
  by_cases ht : tau3 (vv 0) (vv 1) (vv 2) < 0.2759
  · exact tri_target (x := vv 1) (y := vv 2) (z := vv 0) (Or.inl rfl) (hP.2.1 1) (hP.2.1 2)
      (hP.2.1 0) (by bb_goal vv []) (by rw [← tau3_rot]; exact ht)
  · exact poly_target (Or.inr rfl) (by norm_num) hQ (by bb_goal vv [quad4]) (by linarith)

/-- `CNICGSF4`. -/
theorem CNICGSF4 : scsArrow {scsStabDiag scs_5M1 0 3} {scs_4M4, scs_3M1} := by
  arrow_start [isScs_4M4, isScs_3M1]
  intro vv hvv hneg
  rw [stab_5M1] at hvv hneg
  have hP := poly_of_BBs (by rw [← stab_5M1]; exact isScs_stab_5M1_03) (by norm_num) hvv
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  have p7 : vv 7 = vv 2 := hP.1 2
  have hz : ¬ Collinear ℝ {0, vv 3, vv (3 + 2)} := by
    rw [show (3 : ℕ) + 2 = 5 from rfl, p5]
    exact nc_swap (poly_nc hP 0 3 (by linarith) (by linarith))
  have hS := pent_slice hP 3 hz
  simp only [Nat.reduceAdd, p5, p6, p7] at hS
  have hQ : PolyCond 4 (quad4 (vv 3) (vv 0) (vv 1) (vv 2)) := by
    have := quad4_poly hP (cyc_of_poly le_rfl hP) (a := 3) (b := 5) (c := 6) (d := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [p5, dist_comm]; linarith) (by rw [p5, p6]; linarith) (by rw [p6, p7]; linarith)
      (by rw [p7]; linarith)
    rwa [p5, p6, p7] at this
  by_cases ht : tau3 (vv 3) (vv 4) (vv 0) < 0.103
  · exact tri_target (x := vv 0) (y := vv 3) (z := vv 4) (Or.inr rfl) (hP.2.1 0) (hP.2.1 3)
      (hP.2.1 4) (by bb_goal vv []) (by rw [tau3_rot]; exact ht)
  · exact poly_target (Or.inl rfl) (by norm_num) hQ (by bb_goal vv [quad4]) (by linarith)

/-- `CNICGSF5`. -/
theorem CNICGSF5 : scsArrow {scsStabDiag scs_5M1 2 4} {scs_3M1, scs_4M5} := by
  arrow_start [isScs_3M1, isScs_4M5]
  intro vv hvv hneg
  rw [stab_5M1] at hvv hneg
  have hP := poly_of_BBs (by rw [← stab_5M1]; exact isScs_stab_5M1_24) (by norm_num) hvv
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  have hS := pent_slice hP 2 (poly_nc hP 2 4 (by linarith) (by linarith))
  simp only [Nat.reduceAdd, p5, p6] at hS
  rw [tauS_quad4_rot, tauS_quad4_rot] at hS
  have hQ : PolyCond 4 (quad4 (vv 0) (vv 1) (vv 2) (vv 4)) :=
    quad4_poly hP (cyc_of_poly le_rfl hP) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by linarith) (by rw [dist_comm]; linarith)
  by_cases ht : tau3 (vv 2) (vv 3) (vv 4) < 0.103
  · exact tri_target (x := vv 4) (y := vv 2) (z := vv 3) (Or.inl rfl) (hP.2.1 4) (hP.2.1 2)
      (hP.2.1 3) (by bb_goal vv []) (by rw [tau3_rot]; exact ht)
  · exact poly_target (Or.inr rfl) (by norm_num) hQ (by bb_goal vv [quad4]) (by linarith)

/-- `AUEAHEH`. -/
theorem AUEAHEH : scsArrow {scsStabDiag scs_4I1 0 2} {scs_3M1} := by
  arrow_start [isScs_3M1]
  intro vv hvv hneg
  rw [stab_4I1] at hvv hneg
  have hP := poly_of_BBs (by rw [← stab_4I1]; exact isScs_stab_4I1_02) (by norm_num) hvv
  rw [taustar_poly (by norm_num) hP, dTame4] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have hS := quad_slice_02 hP (poly_nc hP 0 2 (by linarith) (by linarith))
  by_cases ht : tau3 (vv 0) (vv 1) (vv 2) < 0.103
  · exact tri_target (x := vv 2) (y := vv 0) (z := vv 1) (Set.mem_singleton _) (hP.2.1 2)
      (hP.2.1 0) (hP.2.1 1) (by bb_goal vv []) (by rw [tau3_rot]; exact ht)
  · exact tri_target (x := vv 0) (y := vv 2) (z := vv 3) (Set.mem_singleton _) (hP.2.1 0)
      (hP.2.1 2) (hP.2.1 3) (by bb_goal vv []) (by rw [tau3_rot]; linarith)

/-- The reductions of the configurations of `scs_5M1`, by cases. -/
theorem core_5M1_02 {vv : ℕ → Space} (hvv : vv ∈ scs_5M1.BBs)
    (hneg : scs_5M1.taustar vv < 0) (h' : dist (vv 0) (vv 2) ≤ cstab) :
    ∃ t ∈ ({scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3, scsStabDiag scs_5M1 2 4,
      scs_5M2} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M1 (by norm_num) hvv
  unfold scs_5M1 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  rw [stab_5M1, stab_5M1, stab_5M1]
  exact stab_target (p := 0) (q := 2) (Or.inl rfl) (by norm_num) hP
    (by bb_goal vv []) (by linarith)

theorem core_5M1_03 {vv : ℕ → Space} (hvv : vv ∈ scs_5M1.BBs)
    (hneg : scs_5M1.taustar vv < 0) (h' : dist (vv 0) (vv 3) ≤ cstab) :
    ∃ t ∈ ({scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3, scsStabDiag scs_5M1 2 4,
      scs_5M2} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M1 (by norm_num) hvv
  unfold scs_5M1 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  rw [stab_5M1, stab_5M1, stab_5M1]
  exact stab_target (p := 0) (q := 3) (Or.inr (Or.inl rfl)) (by norm_num) hP
    (by bb_goal vv []) (by linarith)

theorem core_5M1_24 {vv : ℕ → Space} (hvv : vv ∈ scs_5M1.BBs)
    (hneg : scs_5M1.taustar vv < 0) (h' : dist (vv 2) (vv 4) ≤ cstab) :
    ∃ t ∈ ({scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3, scsStabDiag scs_5M1 2 4,
      scs_5M2} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M1 (by norm_num) hvv
  unfold scs_5M1 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  rw [stab_5M1, stab_5M1, stab_5M1]
  exact stab_target (p := 2) (q := 4) (Or.inr (Or.inr (Or.inl rfl))) (by norm_num) hP
    (by bb_goal vv []) (by linarith)

theorem core_5M1_14 {vv : ℕ → Space} (hvv : vv ∈ scs_5M1.BBs)
    (hneg : scs_5M1.taustar vv < 0) (h' : dist (vv 1) (vv 4) ≤ cstab) :
    ∃ t ∈ ({scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3, scsStabDiag scs_5M1 2 4,
      scs_5M2} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M1 (by norm_num) hvv
  unfold scs_5M1 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  rw [stab_5M1, stab_5M1, stab_5M1]
  exact stab_target (p := 0) (q := 2) (Or.inl rfl) (by norm_num)
    (refl_poly (by norm_num) hP 1) (by bb_goal vv [p5, p6])
    (by rw [tauS_refl5 hP.1]; linarith)

theorem core_5M1_13 {vv : ℕ → Space} (hvv : vv ∈ scs_5M1.BBs)
    (hneg : scs_5M1.taustar vv < 0) (h' : dist (vv 1) (vv 3) ≤ cstab) :
    ∃ t ∈ ({scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3, scsStabDiag scs_5M1 2 4,
      scs_5M2} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M1 (by norm_num) hvv
  unfold scs_5M1 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  rw [stab_5M1, stab_5M1, stab_5M1]
  exact stab_target (p := 0) (q := 3) (Or.inr (Or.inl rfl)) (by norm_num)
    (refl_poly (by norm_num) hP 1) (by bb_goal vv [p5, p6])
    (by rw [tauS_refl5 hP.1]; linarith)

theorem core_5M1_all {vv : ℕ → Space} (hvv : vv ∈ scs_5M1.BBs)
    (hneg : scs_5M1.taustar vv < 0) (h02 : cstab ≤ dist (vv 0) (vv 2))
    (h03 : cstab ≤ dist (vv 0) (vv 3)) (h24 : cstab ≤ dist (vv 2) (vv 4))
    (h14 : cstab ≤ dist (vv 1) (vv 4)) (h13 : cstab ≤ dist (vv 1) (vv 3)) :
    ∃ t ∈ ({scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3, scsStabDiag scs_5M1 2 4,
      scs_5M2} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M1 (by norm_num) hvv
  unfold scs_5M1 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  rw [stab_5M1, stab_5M1, stab_5M1]
  exact poly_target (Or.inr (Or.inr (Or.inr rfl))) (by norm_num) hP (by bb_goal vv [])
    (by linarith)

/-- The reduction of the configurations of `scs_5M1`. -/
theorem core_5M1 {vv : ℕ → Space} (hvv : vv ∈ scs_5M1.BBs) (hneg : scs_5M1.taustar vv < 0) :
    ∃ t ∈ ({scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3, scsStabDiag scs_5M1 2 4,
      scs_5M2} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  by_cases h02 : cstab ≤ dist (vv 0) (vv 2)
  swap
  · exact core_5M1_02 hvv hneg (le_of_lt (not_le.1 h02))
  by_cases h03 : cstab ≤ dist (vv 0) (vv 3)
  swap
  · exact core_5M1_03 hvv hneg (le_of_lt (not_le.1 h03))
  by_cases h24 : cstab ≤ dist (vv 2) (vv 4)
  swap
  · exact core_5M1_24 hvv hneg (le_of_lt (not_le.1 h24))
  by_cases h14 : cstab ≤ dist (vv 1) (vv 4)
  swap
  · exact core_5M1_14 hvv hneg (le_of_lt (not_le.1 h14))
  by_cases h13 : cstab ≤ dist (vv 1) (vv 3)
  swap
  · exact core_5M1_13 hvv hneg (le_of_lt (not_le.1 h13))
  exact core_5M1_all hvv hneg h02 h03 h24 h14 h13

/-- `OTMTOTJ4`. -/
theorem OTMTOTJ4 : scsArrow {scs_5M1} {scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3,
    scsStabDiag scs_5M1 2 4, scs_5M2} := by
  arrow_start [isScs_stab_5M1_02, isScs_stab_5M1_03, isScs_stab_5M1_24, isScs_5M2]
  intro vv hvv hneg
  exact core_5M1 hvv hneg

/-- `OTMTOTJ3`. -/
theorem OTMTOTJ3 : scsArrow {scs_5I3} {scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3,
    scsStabDiag scs_5M1 2 4, scs_5M2} := by
  arrow_start [isScs_stab_5M1_02, isScs_stab_5M1_03, isScs_stab_5M1_24, isScs_5M2]
  intro vv hvv hneg
  unfold scs_5I3 at hvv hneg
  have H := BBs_dist hvv
  apply core_5M1 (vv := vv)
  · unfold scs_5M1
    exact BBs_bounds (by norm_num) hvv (periodic2_funlist _ _ _) (periodic2_funlist _ _ _)
      (by bb_bash H)
  · unfold scs_5M1
    rw [taustar_mk] at hneg ⊢
    exact hneg

/-- `VQFYMZY`. -/
theorem VQFYMZY : scsArrow {scs_4I3} {scs_4M6, scs_4T4} := by
  arrow_start [isScs_4M6, isScs_4T4]
  intro vv hvv hneg
  have hP := poly_of_BBs isScs_4I3 (by norm_num) hvv
  unfold scs_4I3 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p4 : vv 4 = vv 0 := hP.1 0
  have p5 : vv 5 = vv 1 := hP.1 1
  by_cases h13 : cstab ≤ dist (vv 1) (vv 3)
  swap
  · have h' := le_of_lt (not_le.1 h13)
    exact poly_target (Or.inr rfl) (by norm_num) hP (by bb_goal vv []) (by linarith)
  by_cases h02 : cstab ≤ dist (vv 0) (vv 2)
  swap
  · have h' := le_of_lt (not_le.1 h02)
    exact poly_target (Or.inr rfl) (by norm_num) (refl_poly (by norm_num) hP 1)
      (by bb_goal vv [p4, p5]) (by rw [tauS_refl4 hP.1]; linarith)
  exact poly_target (Or.inl rfl) (by norm_num) hP (by bb_goal vv []) (by linarith)

/-- `BNAWVNH`. -/
theorem BNAWVNH : scsArrow {scs_4M2} {scs_4M6, scs_3M1, scs_3T4} := by
  arrow_start [isScs_4M6, isScs_3M1, isScs_3T4]
  intro vv hvv hneg
  have hP := poly_of_BBs isScs_4M2 (by norm_num) hvv
  unfold scs_4M2 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  by_cases h13 : cstab ≤ dist (vv 1) (vv 3)
  swap
  · have h' := le_of_lt (not_le.1 h13)
    have hS := quad_slice_13 hP (poly_nc hP 1 3 (by linarith) (by linarith))
    by_cases ht : tau3 (vv 3) (vv 0) (vv 1) < 0.2759
    · exact tri_target (x := vv 3) (y := vv 0) (z := vv 1) (Or.inr (Or.inr rfl)) (hP.2.1 3)
        (hP.2.1 0) (hP.2.1 1) (by bb_goal vv []) ht
    · exact tri_target (x := vv 3) (y := vv 1) (z := vv 2) (Or.inr (Or.inl rfl)) (hP.2.1 3)
        (hP.2.1 1) (hP.2.1 2) (by bb_goal vv []) (by rw [tau3_rot]; linarith)
  by_cases h02 : cstab ≤ dist (vv 0) (vv 2)
  swap
  · have h' := le_of_lt (not_le.1 h02)
    have hS := quad_slice_02 hP (poly_nc hP 0 2 (by linarith) (by linarith))
    by_cases ht : tau3 (vv 0) (vv 1) (vv 2) < 0.2759
    · exact tri_target (x := vv 1) (y := vv 2) (z := vv 0) (Or.inr (Or.inr rfl)) (hP.2.1 1)
        (hP.2.1 2) (hP.2.1 0) (by bb_goal vv []) (by rw [← tau3_rot]; exact ht)
    · exact tri_target (x := vv 0) (y := vv 2) (z := vv 3) (Or.inr (Or.inl rfl)) (hP.2.1 0)
        (hP.2.1 2) (hP.2.1 3) (by bb_goal vv []) (by rw [tau3_rot]; linarith)
  exact poly_target (Or.inl rfl) (by norm_num) hP (by bb_goal vv []) (by linarith)

/-- `RAWZDIB`. -/
theorem RAWZDIB : scsArrow {scs_4M3} {scs_4M6, scs_3T1, scs_3T6} := by
  arrow_start [isScs_4M6, isScs_3T1, isScs_3T6]
  intro vv hvv hneg
  have hP := poly_of_BBs isScs_4M3 (by norm_num) hvv
  unfold scs_4M3 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  by_cases h13 : cstab ≤ dist (vv 1) (vv 3)
  swap
  · have h' := le_of_lt (not_le.1 h13)
    have hS := quad_slice_13 hP (poly_nc hP 1 3 (by linarith) (by linarith))
    by_cases ht : tau3 (vv 3) (vv 0) (vv 1) < 0.4348
    · exact tri_target (x := vv 0) (y := vv 1) (z := vv 3) (Or.inr (Or.inr rfl)) (hP.2.1 0)
        (hP.2.1 1) (hP.2.1 3) (by bb_goal vv []) (by rw [← tau3_rot]; exact ht)
    · exact tri_target (x := vv 3) (y := vv 1) (z := vv 2) (Or.inr (Or.inl rfl)) (hP.2.1 3)
        (hP.2.1 1) (hP.2.1 2) (by bb_goal vv []) (by rw [tau3_rot]; linarith)
  by_cases h02 : cstab ≤ dist (vv 0) (vv 2)
  swap
  · have h' := le_of_lt (not_le.1 h02)
    have hS := quad_slice_02 hP (poly_nc hP 0 2 (by linarith) (by linarith))
    by_cases ht : tau3 (vv 0) (vv 1) (vv 2) < 0.4348
    · exact tri_target (x := vv 2) (y := vv 0) (z := vv 1) (Or.inr (Or.inr rfl)) (hP.2.1 2)
        (hP.2.1 0) (hP.2.1 1) (by bb_goal vv []) (by rw [tau3_rot]; exact ht)
    · exact tri_target (x := vv 0) (y := vv 2) (z := vv 3) (Or.inr (Or.inl rfl)) (hP.2.1 0)
        (hP.2.1 2) (hP.2.1 3) (by bb_goal vv []) (by rw [tau3_rot]; linarith)
  exact poly_target (Or.inl rfl) (by norm_num) hP (by bb_goal vv []) (by linarith)

/-- `MFKLVDK`. -/
theorem MFKLVDK : scsArrow {scs_4M4} {scs_4M7, scs_3T3, scs_3M1, scs_3T4} := by
  arrow_start [isScs_4M7, isScs_3T3, isScs_3M1, isScs_3T4]
  intro vv hvv hneg
  have hP := poly_of_BBs isScs_4M4 (by norm_num) hvv
  unfold scs_4M4 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  by_cases h13 : cstab ≤ dist (vv 1) (vv 3)
  swap
  · have h' := le_of_lt (not_le.1 h13)
    have hS := quad_slice_13 hP (poly_nc hP 1 3 (by linarith) (by linarith))
    by_cases ht : tau3 (vv 3) (vv 0) (vv 1) < 0.2759
    · exact tri_target (x := vv 3) (y := vv 0) (z := vv 1) (Or.inr (Or.inr (Or.inr rfl)))
        (hP.2.1 3) (hP.2.1 0) (hP.2.1 1) (by bb_goal vv []) ht
    · exact tri_target (x := vv 2) (y := vv 3) (z := vv 1) (Or.inr (Or.inr (Or.inr rfl)))
        (hP.2.1 2) (hP.2.1 3) (hP.2.1 1) (by bb_goal vv []) (by rw [← tau3_rot]; linarith)
  by_cases h02 : cstab ≤ dist (vv 0) (vv 2)
  swap
  · have h' := le_of_lt (not_le.1 h02)
    have hS := quad_slice_02 hP (poly_nc hP 0 2 (by linarith) (by linarith))
    by_cases ht : tau3 (vv 0) (vv 1) (vv 2) < 0.476
    · exact tri_target (x := vv 0) (y := vv 1) (z := vv 2) (Or.inr (Or.inl rfl)) (hP.2.1 0)
        (hP.2.1 1) (hP.2.1 2) (by bb_goal vv []) ht
    · exact tri_target (x := vv 0) (y := vv 2) (z := vv 3) (Or.inr (Or.inr (Or.inl rfl)))
        (hP.2.1 0) (hP.2.1 2) (hP.2.1 3) (by bb_goal vv []) (by rw [tau3_rot]; linarith)
  exact poly_target (Or.inl rfl) (by norm_num) hP (by bb_goal vv []) (by linarith)

/-- `RYPDIXT`. -/
theorem RYPDIXT : scsArrow {scs_4M5} {scs_4M8, scs_3T4} := by
  arrow_start [isScs_4M8, isScs_3T4]
  intro vv hvv hneg
  have hP := poly_of_BBs isScs_4M5 (by norm_num) hvv
  unfold scs_4M5 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  by_cases h13 : cstab ≤ dist (vv 1) (vv 3)
  swap
  · have h' := le_of_lt (not_le.1 h13)
    have hS := quad_slice_13 hP (poly_nc hP 1 3 (by linarith) (by linarith))
    by_cases ht : tau3 (vv 3) (vv 0) (vv 1) < 0.2759
    · exact tri_target (x := vv 3) (y := vv 0) (z := vv 1) (Or.inr rfl) (hP.2.1 3)
        (hP.2.1 0) (hP.2.1 1) (by bb_goal vv []) ht
    · exact tri_target (x := vv 1) (y := vv 2) (z := vv 3) (Or.inr rfl) (hP.2.1 1)
        (hP.2.1 2) (hP.2.1 3) (by bb_goal vv []) (by linarith)
  by_cases h02 : cstab ≤ dist (vv 0) (vv 2)
  swap
  · have h' := le_of_lt (not_le.1 h02)
    have hS := quad_slice_02 hP (poly_nc hP 0 2 (by linarith) (by linarith))
    by_cases ht : tau3 (vv 0) (vv 1) (vv 2) < 0.2759
    · exact tri_target (x := vv 1) (y := vv 2) (z := vv 0) (Or.inr rfl) (hP.2.1 1)
        (hP.2.1 2) (hP.2.1 0) (by bb_goal vv []) (by rw [← tau3_rot]; exact ht)
    · exact tri_target (x := vv 3) (y := vv 0) (z := vv 2) (Or.inr rfl) (hP.2.1 3)
        (hP.2.1 0) (hP.2.1 2) (by bb_goal vv []) (by rw [← tau3_rot]; linarith)
  exact poly_target (Or.inl rfl) (by norm_num) hP (by bb_goal vv []) (by linarith)

/-- `FYSSVEV`.  In Flyspeck this is derived from the deformations of a minimizer; they are not
needed, as a configuration with both diagonals at least `3.01` is a configuration of
`scs_4I2`. -/
theorem FYSSVEV : scsArrow {scs_4I1} {scs_4I2, scsStabDiag scs_4I1 0 2} := by
  arrow_start [isScs_4I2, isScs_stab_4I1_02]
  intro vv hvv hneg
  have hP := poly_of_BBs isScs_4I1 (by norm_num) hvv
  unfold scs_4I1 at hvv hneg
  rw [taustar_poly (by norm_num) hP, dTame4] at hneg
  have H := BBs_dist hvv
  have key : ∀ c, dist (vv c) (vv (c + 2)) ≤ cstab →
      ∃ t ∈ ({scs_4I2, scsStabDiag scs_4I1 0 2} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
    intro c hc
    refine ⟨scsStabDiag scs_4I1 0 2, Or.inr rfl, fun i => vv (i + c), ?_, ?_⟩
    · rw [stab_4I1]
      exact stab_shift hvv (by norm_num) hP c 2 (by norm_num) hc
    · rw [stab_4I1, taustar_poly (by norm_num) (shift_poly hP c), tauS_shift hP.1 c, dTame4]
      exact hneg
  by_cases h02 : cstab ≤ dist (vv 0) (vv 2)
  swap
  · exact key 0 (le_of_lt (not_le.1 h02))
  by_cases h13 : cstab ≤ dist (vv 1) (vv 3)
  swap
  · exact key 1 (le_of_lt (not_le.1 h13))
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  refine ⟨scs_4I2, Or.inl rfl, vv, ?_, ?_⟩
  · exact mem_BBs_poly (by norm_num) hP (periodic2_csAdj _ _ _) (periodic2_csAdj _ _ _)
      (by bb_goal vv [])
  · unfold scs_4I2
    rw [taustar_poly (by norm_num) hP]
    norm_num at hneg ⊢
    linarith

end Kepler.Sample
