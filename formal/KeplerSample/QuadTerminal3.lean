/-
Sample port: the terminal quadrilateral `scs_4T2` of `OCBICBY` (`local/terminal.hl`,
`ineq_5691615370_asym`, `empty_4T2`), from the nonlinear inequalities
`main_nonlinear_terminal_v11`.

Both diagonals of the quadrilateral are `3`.

* `quad_perimeter`: the four sides of a quadrilateral with the two diagonals `3` have sum more
  than `8.472` (the inequality `5691615370`, which is stated for one order of the sides).
* `tri_diag3`: the three bounds of a triangle with one side `3` (the inequalities
  `9563139965 d`, `e` and `f`).
* `empty_4T2`: the quadrilateral is cut by the diagonal from node 0 to node 2.
* `scsTerminals_of_three`: `ScsTerminals` from the three systems that are left.
-/
import KeplerSample.QuadTerminal2

namespace Kepler.Sample
open Set Function Real

/-- `ineq_5691615370_asym`, from the inequality `5691615370` alone.  The sides are `a b c d` in
the cyclic order. -/
theorem quad_perimeter_of (i : Flyspeck.r_5691615370) {a b c d : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25)
    (hc : 2 ≤ c ∧ c ≤ 63 / 25) (hd : 2 ≤ d ∧ d ≤ 63 / 25) :
    Flyspeck.delta_y 3 a d 3 c b < 0 ∨ a + b + c + d > 1059 / 125 := by
  have core : ∀ a b c d : ℝ, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) →
      (2 ≤ c ∧ c ≤ 63 / 25) → (2 ≤ d ∧ d ≤ 63 / 25) → b ≤ a → c ≤ a → d ≤ a → b ≤ d →
      Flyspeck.delta_y 3 a d 3 c b < 0 ∨ a + b + c + d > 1059 / 125 := by
    intro a b c d ha hb hc hd h1 h2 h3 h4
    have key := i 3 a d 3 c b
    simp only [Flyspeck.r_5691615370, Flyspeck.ineq] at key
    rcases key ⟨le_refl _, le_refl _⟩ ha hd ⟨le_refl _, le_refl _⟩ hc hb with
      h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
    all_goals linarith
  have refl : ∀ a b c d : ℝ,
      Flyspeck.delta_y 3 a d 3 c b = Flyspeck.delta_y 3 a b 3 c d := by
    intro a b c d
    unfold Flyspeck.delta_y Flyspeck.delta_x
    ring
  have rot : ∀ a b c d : ℝ,
      Flyspeck.delta_y 3 a d 3 c b = Flyspeck.delta_y 3 b a 3 d c := by
    intro a b c d
    unfold Flyspeck.delta_y Flyspeck.delta_x
    ring
  have core2 : ∀ a b c d : ℝ, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) →
      (2 ≤ c ∧ c ≤ 63 / 25) → (2 ≤ d ∧ d ≤ 63 / 25) → b ≤ a → c ≤ a → d ≤ a →
      Flyspeck.delta_y 3 a d 3 c b < 0 ∨ a + b + c + d > 1059 / 125 := by
    intro a b c d ha hb hc hd h1 h2 h3
    rcases le_total b d with h4 | h4
    · exact core a b c d ha hb hc hd h1 h2 h3 h4
    · rcases core a d c b ha hd hc hb h3 h2 h1 h4 with h | h
      · exact Or.inl (by rw [refl a b c d]; exact h)
      · exact Or.inr (by linarith)
  have hmax : (b ≤ a ∧ c ≤ a ∧ d ≤ a) ∨ (c ≤ b ∧ d ≤ b ∧ a ≤ b) ∨ (d ≤ c ∧ a ≤ c ∧ b ≤ c) ∨
      (a ≤ d ∧ b ≤ d ∧ c ≤ d) := by
    rcases le_total a b with h1 | h1 <;> rcases le_total a c with h2 | h2 <;>
      rcases le_total a d with h3 | h3 <;> rcases le_total b c with h4 | h4 <;>
      rcases le_total b d with h5 | h5 <;> rcases le_total c d with h6 | h6 <;>
      first
      | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))
  rcases hmax with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact core2 a b c d ha hb hc hd h1 h2 h3
  · rcases core2 b c d a hb hc hd ha h1 h2 h3 with h | h
    · exact Or.inl (by rw [rot a b c d]; exact h)
    · exact Or.inr (by linarith)
  · rcases core2 c d a b hc hd ha hb h1 h2 h3 with h | h
    · exact Or.inl (by rw [rot a b c d, rot b c d a]; exact h)
    · exact Or.inr (by linarith)
  · rcases core2 d a b c hd ha hb hc h1 h2 h3 with h | h
    · exact Or.inl (by rw [rot a b c d, rot b c d a, rot c d a b]; exact h)
    · exact Or.inr (by linarith)

section terminals
variable (tm : Flyspeck.P_main_nonlinear_terminal_v11)
include tm

/-- `ineq_5691615370_asym`.  The sides are `a b c d` in the cyclic order. -/
theorem quad_perimeter {a b c d : ℝ} (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25)
    (hc : 2 ≤ c ∧ c ≤ 63 / 25) (hd : 2 ≤ d ∧ d ≤ 63 / 25) :
    Flyspeck.delta_y 3 a d 3 c b < 0 ∨ a + b + c + d > 1059 / 125 :=
  quad_perimeter_of tm.i5691615370 ha hb hc hd

/-- The inequalities `9563139965 d`, `e` and `f`: a triangle with the side `3` opposite the
first node, and the other sides `p` and `q`. -/
theorem tri_diag3 {y1 y2 y3 p q : ℝ} (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (bp : 2 ≤ p ∧ p ≤ 63 / 25) (bq : 2 ≤ q ∧ q ≤ 63 / 25) :
    Flyspeck.taum y1 y2 y3 3 p q > 23 / 200 ∧
      (p ≤ 309 / 125 → q ≤ 309 / 125 →
        Flyspeck.taum y1 y2 y3 3 p q + 1 / 2 * (1059 / 125 / 2 - p - q) > 467 / 1000 / 2) ∧
      (2467 / 1000 ≤ p ∨ 2467 / 1000 ≤ q →
        Flyspeck.taum y1 y2 y3 3 p q > 467 / 1000 - 23 / 200) := by
  refine ⟨?_, ?_, ?_⟩
  · have key := tm.i9563139965_f y1 y2 y3 3 p q
    simp only [Flyspeck.r_9563139965_f, Flyspeck.ineq, two_h0_eq] at key
    exact key b1 b2 b3 ⟨le_refl _, le_refl _⟩ bp bq
  · intro hp hq
    have key := tm.i9563139965_d y1 y2 y3 3 p q
    simp only [Flyspeck.r_9563139965_d, Flyspeck.ineq, two_h0_eq] at key
    have := key b1 b2 b3 ⟨le_refl _, le_refl _⟩ ⟨bp.1, hp⟩ ⟨bq.1, hq⟩
    linarith
  · rintro (h | h)
    · have key := tm.i9563139965_e y1 y2 y3 3 p q
      simp only [Flyspeck.r_9563139965_e, Flyspeck.ineq, two_h0_eq] at key
      exact key b1 b2 b3 ⟨le_refl _, le_refl _⟩ ⟨h, bp.2⟩ bq
    · have key := tm.i9563139965_e y1 y3 y2 3 q p
      simp only [Flyspeck.r_9563139965_e, Flyspeck.ineq, two_h0_eq] at key
      rw [taum_sym y1 y2 y3 3 p q] at key
      exact key b1 b3 b2 ⟨le_refl _, le_refl _⟩ ⟨h, bq.2⟩ bp

/-- `empty_4T2`, from the inequalities `5691615370` and `9563139965 d`, `e`, `f`. -/
theorem empty_4T2 : scsArrow {scs_4T2} ∅ := by
  have c2 := two_h0_eq'
  unfold scs_4T2
  apply quad_arrow
  · intro i j h
    exact csAdj_pos (by norm_num) (by norm_num) h
  intro vv hV hper hb hinj hc
  have nb : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25 := fun i => by
    have := annulus_norm (hV ⟨i, rfl⟩)
    exact ⟨this.1, by linarith [this.2]⟩
  obtain ⟨a01, a12, a23, a03, a02, a13⟩ := csAdj4 2 3
  obtain ⟨b01, b12, b23, b03, b02, b13⟩ := csAdj4 (2 * h0) 3
  have h01 := hb 0 1
  have h12 := hb 1 2
  have h23 := hb 2 3
  have h03 := hb 0 3
  have h02 := hb 0 2
  have h13 := hb 1 3
  rw [a01, b01, c2] at h01
  rw [a12, b12, c2] at h12
  rw [a23, b23, c2] at h23
  rw [a03, b03, c2] at h03
  rw [a02, b02] at h02
  rw [a13, b13] at h13
  have e02 : dist (vv 0) (vv 2) = 3 := le_antisymm h02.2 h02.1
  have e13 : dist (vv 1) (vv 3) = 3 := le_antisymm h13.2 h13.1
  have e20 : dist (vv 2) (vv 0) = 3 := by rw [dist_comm]; exact e02
  have e30 : dist (vv 3) (vv 0) = dist (vv 0) (vv 3) := dist_comm _ _
  have nc01 := annulus_nc (nb 0) (nb 1) h01.1 (by linarith [h01.2])
  have nc12 := annulus_nc (nb 1) (nb 2) h12.1 (by linarith [h12.2])
  have nc23 := annulus_nc (nb 2) (nb 3) h23.1 (by linarith [h23.2])
  have nc02 := annulus_nc (nb 0) (nb 2) (by linarith) (by linarith)
  have nc20 := annulus_nc (nb 2) (nb 0) (by linarith) (by linarith)
  have nc30 := annulus_nc (nb 3) (nb 0) (by linarith [h03.1]) (by linarith [h03.2])
  rw [quad_split_02 hper hinj hc nc02, tau3_eq_taum_nc nc01 nc02 nc12,
    tau3_eq_taum_nc nc23 nc20 nc30, e02, e20, e30]
  -- the perimeter
  have hD : 0 ≤ Flyspeck.delta_y 3 (dist (vv 0) (vv 1)) (dist (vv 0) (vv 3)) 3
      (dist (vv 2) (vv 3)) (dist (vv 1) (vv 2)) := by
    have h := delta_four (vv 0) (vv 1) (vv 2) (vv 3)
    rw [e02, e13] at h
    unfold Flyspeck.delta_y
    rw [Flyspeck.Derive.delta_x_eq]
    convert h using 1
    unfold FS.delta_x
    ring
  have hP : dist (vv 0) (vv 1) + dist (vv 1) (vv 2) + dist (vv 2) (vv 3) + dist (vv 0) (vv 3) >
      1059 / 125 := by
    rcases quad_perimeter tm h01 h12 h23 h03 with h | h
    · linarith
    · exact h
  -- the two triangles
  have eA := taum_rot ‖vv 0‖ ‖vv 1‖ ‖vv 2‖ (dist (vv 1) (vv 2)) 3 (dist (vv 0) (vv 1))
  have eB := taum_rot ‖vv 2‖ ‖vv 3‖ ‖vv 0‖ (dist (vv 0) (vv 3)) 3 (dist (vv 2) (vv 3))
  obtain ⟨fA, dA, gA⟩ := tri_diag3 tm (nb 1) (nb 2) (nb 0) h01 h12
  obtain ⟨fB, dB, gB⟩ := tri_diag3 tm (nb 3) (nb 0) (nb 2) h23 h03
  rw [eA] at fA dA gA
  rw [eB] at fB dB gB
  by_cases hs : dist (vv 0) (vv 1) ≤ 309 / 125 ∧ dist (vv 1) (vv 2) ≤ 309 / 125 ∧
      dist (vv 2) (vv 3) ≤ 309 / 125 ∧ dist (vv 0) (vv 3) ≤ 309 / 125
  · obtain ⟨s1, s2, s3, s4⟩ := hs
    have := dA s1 s2
    have := dB s3 s4
    linarith
  · by_cases hA : 2467 / 1000 ≤ dist (vv 0) (vv 1) ∨ 2467 / 1000 ≤ dist (vv 1) (vv 2)
    · have := gA hA
      linarith
    · by_cases hB : 2467 / 1000 ≤ dist (vv 2) (vv 3) ∨ 2467 / 1000 ≤ dist (vv 0) (vv 3)
      · have := gB hB
        linarith
      · exfalso
        rw [not_or, not_le, not_le] at hA hB
        exact hs ⟨by linarith [hA.1], by linarith [hA.2], by linarith [hB.1], by linarith [hB.2]⟩

/-- The terminal systems, from the nonlinear inequalities and the three systems `scs_6T1`,
`scs_5T1` and `scs_4T3`. -/
theorem scsTerminals_of_three (t6T1 : scsArrow {scs_6T1} ∅) (t5T1 : scsArrow {scs_5T1} ∅)
    (t4T3 : scsArrow {scs_4T3} ∅) : ScsTerminals :=
  scsTerminals_of_quads tm t6T1 t5T1 empty_4T1 (empty_4T2 tm) t4T3 (empty_4T4 tm) (empty_4T5 tm)

end terminals

end Kepler.Sample
