/-
Sample port: the first reductions of the pentagons (`local/OTMTOTJ.hl`).

* `stab_shift`: a configuration of a system given by `csAdj` with a diagonal of length at most
  `3.01` is, rotated, a configuration of the system with that diagonal stabilized
  (`SCS_..._BERAK_BY_CSTAB`, `SET_EQ_DIAG_STAB_...`).
* `tauS_refl5`, `tauS_refl4`: `tauS` of a reflected pentagon and quadrilateral.
* `OTMTOTJ1`, `OTMTOTJ2`, `OTMTOTJ3`, `OTMTOTJ4`.
-/
import KeplerSample.ArrowScs

namespace Kepler.Sample
open Set Function Real

local notation "s8" => Flyspeck.sqrt8

theorem mod_add_iff (k c x y : ℕ) : (x + c) % k = (y + c) % k ↔ x % k = y % k :=
  ⟨fun h => Nat.ModEq.add_right_cancel' c h, fun h => Nat.ModEq.add_right c h⟩

theorem csAdj_shift (k : ℕ) (a1 a2 : ℝ) (i j c : ℕ) :
    csAdj k a1 a2 (i + c) (j + c) = csAdj k a1 a2 i j := by
  unfold csAdj
  rw [add_right_comm i c 1, add_right_comm j c 1]
  simp only [mod_add_iff]

/-- The bounds of a configuration `vv`, for the pairs of indices up to `5`. -/
macro "bb_facts" H:ident : tactic => `(tactic|
  (have h01 := $H 0 1
   have h02 := $H 0 2
   have h03 := $H 0 3
   have h04 := $H 0 4
   have h05 := $H 0 5
   have h12 := $H 1 2
   have h13 := $H 1 3
   have h14 := $H 1 4
   have h15 := $H 1 5
   have h23 := $H 2 3
   have h24 := $H 2 4
   have h25 := $H 2 5
   have h34 := $H 3 4
   have h35 := $H 3 5
   have h45 := $H 4 5
   simp [funlist, psort, assocD, csAdj, stabB] at h01 h02 h03 h04 h05 h12 h13 h14
   simp [funlist, psort, assocD, csAdj, stabB] at h15 h23 h24 h25 h34 h35 h45))

/-- The bounds of a system for a sequence made from `vv`, from the facts at hand. -/
macro "bb_goal" vv:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (obtain ⟨hh, h8, h8', hc⟩ := scs_consts
   intro i hi j hj
   interval_cases i <;> interval_cases j <;>
     simp [funlist, psort, assocD, csAdj, stabB, dist_neg_neg, tri3,
       dist_comm ($vv 1) ($vv 0), dist_comm ($vv 2) ($vv 0), dist_comm ($vv 3) ($vv 0),
       dist_comm ($vv 4) ($vv 0), dist_comm ($vv 5) ($vv 0), dist_comm ($vv 2) ($vv 1),
       dist_comm ($vv 3) ($vv 1), dist_comm ($vv 4) ($vv 1), dist_comm ($vv 5) ($vv 1),
       dist_comm ($vv 3) ($vv 2), dist_comm ($vv 4) ($vv 2), dist_comm ($vv 5) ($vv 2),
       dist_comm ($vv 4) ($vv 3), dist_comm ($vv 5) ($vv 3), dist_comm ($vv 5) ($vv 4),
       $ls,*] <;>
     first
     | done
     | linarith
     | (constructor <;> linarith)))

section
variable {vv : ℕ → Space}

/-- A rotated configuration with a short diagonal. -/
theorem stab_shift {k : ℕ} {d a1 a2 b1 b2 : ℝ}
    (hvv : vv ∈ (mkUnadorned k d (csAdj k a1 a2) (csAdj k b1 b2)).BBs) (hk : 3 < k)
    (hP : PolyCond k vv) (c q : ℕ) (hq : q < k) (hc : dist (vv c) (vv (c + q)) ≤ cstab) :
    (fun i => vv (i + c)) ∈
      (mkUnadorned k d (csAdj k a1 a2) (stabB k (csAdj k b1 b2) 0 q)).BBs := by
  have H := BBs_dist hvv
  refine mem_BBs_poly hk (shift_poly hP c) (periodic2_csAdj _ _ _)
    (periodic2_stab (periodic2_csAdj _ _ _) _ _) ?_
  intro i hi j hj
  show csAdj k a1 a2 i j ≤ dist (vv (i + c)) (vv (j + c)) ∧
    dist (vv (i + c)) (vv (j + c)) ≤ stabB k (csAdj k b1 b2) 0 q i j
  have h1 := H (i + c) (j + c)
  rw [csAdj_shift, csAdj_shift] at h1
  refine ⟨h1.1, ?_⟩
  unfold stabB
  split_ifs with hp
  · unfold psort at hp
    simp only [Nat.zero_mod, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj,
      Nat.zero_le, ↓reduceIte] at hp
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [zero_add, add_comm]
      exact hc
    · simp only [hij, ↓reduceIte, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [zero_add, add_comm, dist_comm]
      exact hc
  · exact h1.2

theorem tauS_refl5 (hper : periodic vv 5) :
    tauS 5 (fun i => -(vv (1 + (5 - i % 5)))) = tauS 5 vv := by
  have p5 : vv 5 = vv 0 := hper 0
  have p6 : vv 6 = vv 1 := hper 1
  have p7 : vv 7 = vv 2 := hper 2
  have p8 : vv 8 = vv 3 := hper 3
  unfold tauS
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, norm_neg, dihV_neg, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceMod, zero_add, p5, p6, p7, p8]
  rw [dihV_swap (vv 1) (vv 0) (vv 2), dihV_swap (vv 0) (vv 4) (vv 1),
    dihV_swap (vv 4) (vv 3) (vv 0), dihV_swap (vv 3) (vv 2) (vv 4),
    dihV_swap (vv 2) (vv 1) (vv 3)]
  ring

theorem tauS_refl4 (hper : periodic vv 4) :
    tauS 4 (fun i => -(vv (1 + (4 - i % 4)))) = tauS 4 vv := by
  have p4 : vv 4 = vv 0 := hper 0
  have p5 : vv 5 = vv 1 := hper 1
  have p6 : vv 6 = vv 2 := hper 2
  unfold tauS
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, norm_neg, dihV_neg, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceMod, zero_add, p4, p5, p6]
  rw [dihV_swap (vv 1) (vv 0) (vv 2), dihV_swap (vv 0) (vv 3) (vv 1),
    dihV_swap (vv 3) (vv 2) (vv 0), dihV_swap (vv 2) (vv 1) (vv 3)]
  ring

/-- A pentagon of a system given by `csAdj` has its diagonals at least `3.01`, or is, rotated,
a configuration of the system with the diagonal `(0, 2)` stabilized. -/
theorem pent_break {d a1 a2 b1 b2 : ℝ}
    (hvv : vv ∈ (mkUnadorned 5 d (csAdj 5 a1 a2) (csAdj 5 b1 b2)).BBs) (hP : PolyCond 5 vv) :
    (cstab ≤ dist (vv 0) (vv 2) ∧ cstab ≤ dist (vv 0) (vv 3) ∧ cstab ≤ dist (vv 1) (vv 3) ∧
      cstab ≤ dist (vv 1) (vv 4) ∧ cstab ≤ dist (vv 2) (vv 4)) ∨
    ∃ ww, ww ∈ (mkUnadorned 5 d (csAdj 5 a1 a2) (stabB 5 (csAdj 5 b1 b2) 0 2)).BBs ∧
      PolyCond 5 ww ∧ tauS 5 ww = tauS 5 vv := by
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  have key : ∀ c, dist (vv c) (vv (c + 2)) ≤ cstab →
      ∃ ww, ww ∈ (mkUnadorned 5 d (csAdj 5 a1 a2) (stabB 5 (csAdj 5 b1 b2) 0 2)).BBs ∧
        PolyCond 5 ww ∧ tauS 5 ww = tauS 5 vv := fun c hc =>
    ⟨_, stab_shift hvv (by norm_num) hP c 2 (by norm_num) hc, shift_poly hP c,
      tauS_shift hP.1 c⟩
  by_cases h1 : cstab ≤ dist (vv 0) (vv 2)
  swap
  · exact Or.inr (key 0 (le_of_lt (not_le.1 h1)))
  by_cases h2 : cstab ≤ dist (vv 0) (vv 3)
  swap
  · refine Or.inr (key 3 ?_)
    rw [show 3 + 2 = 5 from rfl, p5, dist_comm]
    exact le_of_lt (not_le.1 h2)
  by_cases h3 : cstab ≤ dist (vv 1) (vv 3)
  swap
  · exact Or.inr (key 1 (le_of_lt (not_le.1 h3)))
  by_cases h4 : cstab ≤ dist (vv 1) (vv 4)
  swap
  · refine Or.inr (key 4 ?_)
    rw [show 4 + 2 = 6 from rfl, p6, dist_comm]
    exact le_of_lt (not_le.1 h4)
  by_cases h5 : cstab ≤ dist (vv 2) (vv 4)
  swap
  · exact Or.inr (key 2 (le_of_lt (not_le.1 h5)))
  exact Or.inl ⟨h1, h2, h3, h4, h5⟩

end

theorem stab_5I1 (p q : ℕ) : scsStabDiag scs_5I1 p q =
    mkUnadorned 5 (dTame 5) (csAdj 5 2 (2 * h0)) (stabB 5 (csAdj 5 (2 * h0) 6) p q) := rfl

theorem stab_5I2 (p q : ℕ) : scsStabDiag scs_5I2 p q =
    mkUnadorned 5 0.616 (csAdj 5 2 s8) (stabB 5 (csAdj 5 (2 * h0) 6) p q) := rfl

theorem dTame5 : dTame 5 = 0.4819 := by
  unfold dTame
  norm_num

/-- `OTMTOTJ1`. -/
theorem OTMTOTJ1 : scsArrow {scs_5I1} {scsStabDiag scs_5I1 0 2, scs_5M2} := by
  refine arrow_of_cfg ?_ ?_ ?_
  · intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    exacts [isScs_stab_5I1_02, isScs_5M2]
  · intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> exact Scs.basic_mk _ _ _ _
  · intro vv hvv hneg
    have hP := poly_of_BBs isScs_5I1 (by norm_num) hvv
    unfold scs_5I1 at hvv hneg
    rw [taustar_poly (by norm_num) hP, dTame5] at hneg
    have H := BBs_dist hvv
    rcases pent_break hvv hP with ⟨h1, h2, h3, h4, h5⟩ | ⟨ww, hww, hPw, e⟩
    · refine ⟨scs_5M2, Or.inr rfl, vv, ?_, ?_⟩
      · bb_facts H
        exact mem_BBs_poly (by norm_num) hP (periodic2_funlist _ _ _) (periodic2_funlist _ _ _)
          (by bb_goal vv [])
      · unfold scs_5M2
        rw [taustar_poly (by norm_num) hP]
        norm_num at hneg ⊢
        linarith
    · refine ⟨_, Or.inl rfl, ww, ?_, ?_⟩
      · rw [stab_5I1]
        exact hww
      · rw [stab_5I1, taustar_poly (by norm_num) hPw, e, dTame5]
        exact hneg

/-- `OTMTOTJ2`. -/
theorem OTMTOTJ2 : scsArrow {scs_5I2} {scsStabDiag scs_5I2 0 2, scs_5M2} := by
  refine arrow_of_cfg ?_ ?_ ?_
  · intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    exacts [isScs_stab_5I2_02, isScs_5M2]
  · intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> exact Scs.basic_mk _ _ _ _
  · intro vv hvv hneg
    have hP := poly_of_BBs isScs_5I2 (by norm_num) hvv
    unfold scs_5I2 at hvv hneg
    rw [taustar_poly (by norm_num) hP] at hneg
    have H := BBs_dist hvv
    rcases pent_break hvv hP with ⟨h1, h2, h3, h4, h5⟩ | ⟨ww, hww, hPw, e⟩
    · refine ⟨scs_5M2, Or.inr rfl, vv, ?_, ?_⟩
      · bb_facts H
        exact mem_BBs_poly (by norm_num) hP (periodic2_funlist _ _ _) (periodic2_funlist _ _ _)
          (by bb_goal vv [])
      · unfold scs_5M2
        rw [taustar_poly (by norm_num) hP]
        exact hneg
    · refine ⟨_, Or.inl rfl, ww, ?_, ?_⟩
      · rw [stab_5I2]
        exact hww
      · rw [stab_5I2, taustar_poly (by norm_num) hPw, e]
        exact hneg

end Kepler.Sample
