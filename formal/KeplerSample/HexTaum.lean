/-
Sample port: the inequality of the terminal hexagon (`local/pent_hex.hl`, `r755_diag`,
`r755_aab`, `r755_abb`, `r755_ikj`, `r755_jik`, `terminal_hex_126_reduction`,
`terminal_hex_135_reduction`, `terminal_hex_taum`).

* `rec_i_j_k`, for `i ≤ j ≤ k`: the 35 inequalities `7550003505 i j k` in the form `HexS`.
* `hexA_sorted`, `hexA_all`: the inequality for the 125 triples of kinds, by `untie` and `sort3`.
* `terminal_hex_taum`: a triangle with edges in `[3.01, 3.915]` and three ears with sides `2`
  have `taum` with sum more than `0.712`, if `eulerA_x` of the triangle is not negative.

The 35 proofs `rec_i_j_k` have one form and are made by a script.
-/
import KeplerSample.HexEar

namespace Kepler.Sample
open Set Function Real

section terminals
variable (tm : Flyspeck.P_main_nonlinear_terminal_v11)
include tm

theorem rec_0_0_0 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 0 = 0 → y4 ≤ y6) (s56 : 0 = 0 → y6 ≤ y5) : HexS 0 0 0 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_0_0 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore0 tm b1 b2 b6
    (fun w bw hw => flat2_126 tm (y3 * y3) (y4 * y4) (y5 * y5) bw b1 b2 b6 hw (by norm_num))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) (dhi126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore0 tm b1 b3 b5
    (fun w bw hw => flat2_135 tm (y2 * y2) (y4 * y4) (y6 * y6) bw b1 b3 b5 hw (by norm_num))
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) (dhi135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_0_1 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 0 = 0 → y4 ≤ y6) (_s56 : 0 = 1 → y6 ≤ y5) : HexS 0 0 1 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_0_1 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore0 tm b1 b2 b6
    (fun w bw hw => flat2_126 tm (y3 * y3) (y4 * y4) (y5 * y5) bw b1 b2 b6 hw (by norm_num))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) (dhi126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore1 h3
  have r45 := s45 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_0_2 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 0 = 0 → y4 ≤ y6) (_s56 : 0 = 2 → y6 ≤ y5) : HexS 0 0 2 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_0_2 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore0 tm b1 b2 b6
    (fun w bw hw => flat2_126 tm (y3 * y3) (y4 * y4) (y5 * y5) bw b1 b2 b6 hw (by norm_num))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) (dhi126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore2 (fun hh => mud135 (z := 2) (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]) hh)
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_0_3 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 0 = 0 → y4 ≤ y6) (_s56 : 0 = 3 → y6 ≤ y5) : HexS 0 0 3 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_0_3 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore0 tm b1 b2 b6
    (fun w bw hw => flat2_126 tm (y3 * y3) (y4 * y4) (y5 * y5) bw b1 b2 b6 hw (by norm_num))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) (dhi126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore3 (mudLs135 y5 (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]))
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_0_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 0 = 0 → y4 ≤ y6) (_s56 : 0 = 4 → y6 ≤ y5) : HexS 0 0 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_0_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore0 tm b1 b2 b6
    (fun w bw hw => flat2_126 tm (y3 * y3) (y4 * y4) (y5 * y5) bw b1 b2 b6 hw (by norm_num))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) (dhi126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_1_1 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 0 = 1 → y4 ≤ y6) (s56 : 1 = 1 → y6 ≤ y5) : HexS 0 1 1 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_1_1 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore1 h2
  obtain ⟨e3, p3, q3⟩ := hcore1 h3
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_1_2 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 0 = 1 → y4 ≤ y6) (_s56 : 1 = 2 → y6 ≤ y5) : HexS 0 1 2 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_1_2 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore1 h2
  obtain ⟨e3, p3, q3⟩ := hcore2 (fun hh => mud135 (z := 2) (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]) hh)
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_1_3 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 0 = 1 → y4 ≤ y6) (_s56 : 1 = 3 → y6 ≤ y5) : HexS 0 1 3 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_1_3 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore1 h2
  obtain ⟨e3, p3, q3⟩ := hcore3 (mudLs135 y5 (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]))
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_1_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 0 = 1 → y4 ≤ y6) (_s56 : 1 = 4 → y6 ≤ y5) : HexS 0 1 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_1_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore1 h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_2_2 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 0 = 2 → y4 ≤ y6) (s56 : 2 = 2 → y6 ≤ y5) : HexS 0 2 2 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_2_2 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore2 (fun hh => mud126 (z := 2) (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]) hh)
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore2 (fun hh => mud135 (z := 2) (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]) hh)
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_2_3 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 0 = 2 → y4 ≤ y6) (_s56 : 2 = 3 → y6 ≤ y5) : HexS 0 2 3 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_2_3 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore2 (fun hh => mud126 (z := 2) (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]) hh)
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore3 (mudLs135 y5 (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]))
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_2_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 0 = 2 → y4 ≤ y6) (_s56 : 2 = 4 → y6 ≤ y5) : HexS 0 2 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_2_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore2 (fun hh => mud126 (z := 2) (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]) hh)
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_3_3 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 0 = 3 → y4 ≤ y6) (s56 : 3 = 3 → y6 ≤ y5) : HexS 0 3 3 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_3_3 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore3 (mudLs126 y6 (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore3 (mudLs135 y5 (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]))
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_3_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 0 = 3 → y4 ≤ y6) (_s56 : 3 = 4 → y6 ≤ y5) : HexS 0 3 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_3_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore3 (mudLs126 y6 (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_0_4_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 0 = 4 → y4 ≤ y6) (s56 : 4 = 4 → y6 ≤ y5) : HexS 0 4 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_0_4_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore0 tm b2 b3 b4
    (fun w bw hw => flat2_234 tm (y1 * y1) (y5 * y5) (y6 * y6) bw b2 b3 b4 hw (by norm_num))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) (dhi234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore4 (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_1_1_1 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 1 = 1 → y4 ≤ y6) (s56 : 1 = 1 → y6 ≤ y5) : HexS 1 1 1 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_1_1_1 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore1 h1
  obtain ⟨e2, p2, q2⟩ := hcore1 h2
  obtain ⟨e3, p3, q3⟩ := hcore1 h3
  have r45 := s45 rfl
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_1_1_2 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 1 = 1 → y4 ≤ y6) (_s56 : 1 = 2 → y6 ≤ y5) : HexS 1 1 2 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_1_1_2 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore1 h1
  obtain ⟨e2, p2, q2⟩ := hcore1 h2
  obtain ⟨e3, p3, q3⟩ := hcore2 (fun hh => mud135 (z := 2) (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]) hh)
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_1_1_3 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 1 = 1 → y4 ≤ y6) (_s56 : 1 = 3 → y6 ≤ y5) : HexS 1 1 3 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_1_1_3 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore1 h1
  obtain ⟨e2, p2, q2⟩ := hcore1 h2
  obtain ⟨e3, p3, q3⟩ := hcore3 (mudLs135 y5 (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]))
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_1_1_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 1 = 1 → y4 ≤ y6) (_s56 : 1 = 4 → y6 ≤ y5) : HexS 1 1 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_1_1_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore1 h1
  obtain ⟨e2, p2, q2⟩ := hcore1 h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_1_2_2 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 1 = 2 → y4 ≤ y6) (s56 : 2 = 2 → y6 ≤ y5) : HexS 1 2 2 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_1_2_2 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore1 h1
  obtain ⟨e2, p2, q2⟩ := hcore2 (fun hh => mud126 (z := 2) (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]) hh)
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore2 (fun hh => mud135 (z := 2) (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]) hh)
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_1_2_3 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 1 = 2 → y4 ≤ y6) (_s56 : 2 = 3 → y6 ≤ y5) : HexS 1 2 3 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_1_2_3 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore1 h1
  obtain ⟨e2, p2, q2⟩ := hcore2 (fun hh => mud126 (z := 2) (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]) hh)
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore3 (mudLs135 y5 (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]))
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_1_2_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 1 = 2 → y4 ≤ y6) (_s56 : 2 = 4 → y6 ≤ y5) : HexS 1 2 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_1_2_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore1 h1
  obtain ⟨e2, p2, q2⟩ := hcore2 (fun hh => mud126 (z := 2) (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]) hh)
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_1_3_3 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 1 = 3 → y4 ≤ y6) (s56 : 3 = 3 → y6 ≤ y5) : HexS 1 3 3 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_1_3_3 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore1 h1
  obtain ⟨e2, p2, q2⟩ := hcore3 (mudLs126 y6 (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore3 (mudLs135 y5 (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]))
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_1_3_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 1 = 3 → y4 ≤ y6) (_s56 : 3 = 4 → y6 ≤ y5) : HexS 1 3 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_1_3_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore1 h1
  obtain ⟨e2, p2, q2⟩ := hcore3 (mudLs126 y6 (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_1_4_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 1 = 4 → y4 ≤ y6) (s56 : 4 = 4 → y6 ≤ y5) : HexS 1 4 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_1_4_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore1 h1
  obtain ⟨e2, p2, q2⟩ := hcore4 (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_2_2_2 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 2 = 2 → y4 ≤ y6) (s56 : 2 = 2 → y6 ≤ y5) : HexS 2 2 2 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_2_2_2 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore2 (fun hh => mud234 (z := 2) (y1 * y1) (y5 * y5) (y6 * y6) (by linarith [b2.1]) (by linarith [b3.1]) hh)
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore2 (fun hh => mud126 (z := 2) (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]) hh)
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore2 (fun hh => mud135 (z := 2) (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]) hh)
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_2_2_3 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 2 = 2 → y4 ≤ y6) (_s56 : 2 = 3 → y6 ≤ y5) : HexS 2 2 3 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_2_2_3 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore2 (fun hh => mud234 (z := 2) (y1 * y1) (y5 * y5) (y6 * y6) (by linarith [b2.1]) (by linarith [b3.1]) hh)
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore2 (fun hh => mud126 (z := 2) (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]) hh)
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore3 (mudLs135 y5 (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]))
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_2_2_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 2 = 2 → y4 ≤ y6) (_s56 : 2 = 4 → y6 ≤ y5) : HexS 2 2 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_2_2_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore2 (fun hh => mud234 (z := 2) (y1 * y1) (y5 * y5) (y6 * y6) (by linarith [b2.1]) (by linarith [b3.1]) hh)
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore2 (fun hh => mud126 (z := 2) (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]) hh)
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_2_3_3 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 2 = 3 → y4 ≤ y6) (s56 : 3 = 3 → y6 ≤ y5) : HexS 2 3 3 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_2_3_3 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore2 (fun hh => mud234 (z := 2) (y1 * y1) (y5 * y5) (y6 * y6) (by linarith [b2.1]) (by linarith [b3.1]) hh)
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore3 (mudLs126 y6 (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore3 (mudLs135 y5 (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]))
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_2_3_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 2 = 3 → y4 ≤ y6) (_s56 : 3 = 4 → y6 ≤ y5) : HexS 2 3 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_2_3_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore2 (fun hh => mud234 (z := 2) (y1 * y1) (y5 * y5) (y6 * y6) (by linarith [b2.1]) (by linarith [b3.1]) hh)
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore3 (mudLs126 y6 (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_2_4_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 2 = 4 → y4 ≤ y6) (s56 : 4 = 4 → y6 ≤ y5) : HexS 2 4 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_2_4_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore2 (fun hh => mud234 (z := 2) (y1 * y1) (y5 * y5) (y6 * y6) (by linarith [b2.1]) (by linarith [b3.1]) hh)
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore4 (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_3_3_3 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 3 = 3 → y4 ≤ y6) (s56 : 3 = 3 → y6 ≤ y5) : HexS 3 3 3 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_3_3_3 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore3 (mudLs234 y4 (y1 * y1) (y5 * y5) (y6 * y6) (by linarith [b2.1]) (by linarith [b3.1]))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore3 (mudLs126 y6 (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore3 (mudLs135 y5 (y2 * y2) (y4 * y4) (y6 * y6) (by linarith [b1.1]) (by linarith [b3.1]))
    (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_3_3_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 3 = 3 → y4 ≤ y6) (_s56 : 3 = 4 → y6 ≤ y5) : HexS 3 3 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_3_3_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore3 (mudLs234 y4 (y1 * y1) (y5 * y5) (y6 * y6) (by linarith [b2.1]) (by linarith [b3.1]))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore3 (mudLs126 y6 (y3 * y3) (y4 * y4) (y5 * y5) (by linarith [b1.1]) (by linarith [b2.1]))
    (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_3_4_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (_s45 : 3 = 4 → y4 ≤ y6) (s56 : 4 = 4 → y6 ≤ y5) : HexS 3 4 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_3_4_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore3 (mudLs234 y4 (y1 * y1) (y5 * y5) (y6 * y6) (by linarith [b2.1]) (by linarith [b3.1]))
    (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore4 (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

theorem rec_4_4_4 (y1 y2 y3 y4 y5 y6 : ℝ) (dom : HexDom y1 y2 y3 y4 y5 y6)
    (s45 : 4 = 4 → y4 ≤ y6) (s56 : 4 = 4 → y6 ≤ y5) : HexS 4 4 4 y1 y2 y3 y4 y5 y6 := by
  intro v1 v2 v3 h1 h2 h3
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := dom
  have key := tm.i7550003505_4_4_4 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
  have key := key b1 b2 b3 b4 b5 b6
  obtain ⟨e1, p1, q1⟩ := hcore4 (dlo234 y2 y3 y4 (y1 * y1) (y5 * y5) (y6 * y6)) h1
  obtain ⟨e2, p2, q2⟩ := hcore4 (dlo126 y1 y2 y6 (y3 * y3) (y4 * y4) (y5 * y5)) h2
  obtain ⟨e3, p3, q3⟩ := hcore4 (dlo135 y1 y3 y5 (y2 * y2) (y4 * y4) (y6 * y6)) h3
  have r45 := s45 rfl
  have r56 := s56 rfl
  repeat' (rcases key with key | key)
  all_goals linarith

/-- The inequality for the kinds in order. -/
theorem hexA_sorted : ∀ i j k, i ≤ j → j ≤ k → HexA i j k := by
  intro i j k hij hjk
  by_cases hk : 5 ≤ k
  · intro y1 y2 y3 y4 y5 y6 _ v1 v2 v3 _ _ h3
    exact absurd h3 (hexOK_ge hk _ _ _ _)
  rw [not_le] at hk
  interval_cases k <;> interval_cases j <;> interval_cases i <;>
    first
    | exact untie (rec_0_0_0 tm)
    | exact untie (rec_0_0_1 tm)
    | exact untie (rec_0_0_2 tm)
    | exact untie (rec_0_0_3 tm)
    | exact untie (rec_0_0_4 tm)
    | exact untie (rec_0_1_1 tm)
    | exact untie (rec_0_1_2 tm)
    | exact untie (rec_0_1_3 tm)
    | exact untie (rec_0_1_4 tm)
    | exact untie (rec_0_2_2 tm)
    | exact untie (rec_0_2_3 tm)
    | exact untie (rec_0_2_4 tm)
    | exact untie (rec_0_3_3 tm)
    | exact untie (rec_0_3_4 tm)
    | exact untie (rec_0_4_4 tm)
    | exact untie (rec_1_1_1 tm)
    | exact untie (rec_1_1_2 tm)
    | exact untie (rec_1_1_3 tm)
    | exact untie (rec_1_1_4 tm)
    | exact untie (rec_1_2_2 tm)
    | exact untie (rec_1_2_3 tm)
    | exact untie (rec_1_2_4 tm)
    | exact untie (rec_1_3_3 tm)
    | exact untie (rec_1_3_4 tm)
    | exact untie (rec_1_4_4 tm)
    | exact untie (rec_2_2_2 tm)
    | exact untie (rec_2_2_3 tm)
    | exact untie (rec_2_2_4 tm)
    | exact untie (rec_2_3_3 tm)
    | exact untie (rec_2_3_4 tm)
    | exact untie (rec_2_4_4 tm)
    | exact untie (rec_3_3_3 tm)
    | exact untie (rec_3_3_4 tm)
    | exact untie (rec_3_4_4 tm)
    | exact untie (rec_4_4_4 tm)

/-- The inequality for all the kinds. -/
theorem hexA_all : ∀ i j k, HexA i j k :=
  sort3 (fun _ _ _ => hexA_23) (fun _ _ _ => hexA_12) (hexA_sorted tm)

/-- `terminal_hex_taum`. -/
theorem terminal_hex_taum {y1 y2 y3 y4 y5 y6 u1 u2 u3 : ℝ} (dom : HexDom y1 y2 y3 y4 y5 y6)
    (c1 : 2 ≤ u1 ∧ u1 ≤ 63 / 25) (c2 : 2 ≤ u2 ∧ u2 ≤ 63 / 25) (c3 : 2 ≤ u3 ∧ u3 ≤ 63 / 25)
    (d1 : 0 ≤ Flyspeck.delta_y u1 y2 y3 y4 2 2) (d2 : 0 ≤ Flyspeck.delta_y u2 y1 y2 y6 2 2)
    (d3 : 0 ≤ Flyspeck.delta_y u3 y1 y3 y5 2 2) :
    89 / 125 < Flyspeck.taum y1 y2 y3 y4 y5 y6 + Flyspeck.taum u1 y2 y3 y4 2 2 +
      Flyspeck.taum u2 y1 y2 y6 2 2 + Flyspeck.taum u3 y1 y3 y5 2 2 := by
  have A := hexA_all tm
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := id dom
  rw [delta_y_ear] at d1 d2 d3
  have s1 : ∀ j k v2 v3, hexOK j y1 y2 y6 v2 → hexOK k y1 y3 y5 v3 →
      89 / 125 - Flyspeck.taum y1 y2 y3 y4 y5 y6 - v2 - v3 < Flyspeck.taum u1 y2 y3 y4 2 2 :=
    fun j k v2 v3 h2 h3 => ear_cases tm b2 b3 b4 c1 d1 (fun i v1 h1 => by
      linarith [A i j k y1 y2 y3 y4 y5 y6 dom v1 v2 v3 h1 h2 h3])
  have s2 : ∀ k v3, hexOK k y1 y3 y5 v3 →
      89 / 125 - Flyspeck.taum y1 y2 y3 y4 y5 y6 - Flyspeck.taum u1 y2 y3 y4 2 2 - v3 <
        Flyspeck.taum u2 y1 y2 y6 2 2 :=
    fun k v3 h3 => ear_cases tm b1 b2 b6 c2 d2 (fun j v2 h2 => by
      linarith [s1 j k v2 v3 h2 h3])
  have s3 := ear_cases tm b1 b3 b5 c3 d3 (fun k v3 h3 => by linarith [s2 k v3 h3])
    (t := 89 / 125 - Flyspeck.taum y1 y2 y3 y4 y5 y6 - Flyspeck.taum u1 y2 y3 y4 2 2 -
      Flyspeck.taum u2 y1 y2 y6 2 2)
  linarith

end terminals

end Kepler.Sample
