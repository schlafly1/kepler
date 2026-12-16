/-
Sample port: the inequality of the terminal pentagon (`terminal_pent_taum` of
`local/pent_hex.hl`).  A triangle with edges `y1 y2 y3` at the origin, opposite edges `2`, `y5`,
`y6` with `y5`, `y6` from `3.01` to `3.237`, carries two ears: one with first edge `u` on the
edge `y6`, one with first edge `v` on the edge `y5`.  If the first ear has `delta ≥ 20`, then the
three values of `taum` have sum more than `0.616`.

The ears are replaced by `taud` (`OWZLKVY4`), and `taud` is minimized in the first edge of each
ear (`ear_min`).

* `pent_012`, `pent_012'`: one ear has `taud ≥ 0.12` (`terminal_pent_taum126_012`,
  `terminal_pent_tau135_012`; the inequalities `3665919985`, `7903347843`, `5546286427`).
* `pent_2`, `pent_2'`: one ear has first edge `2` (`terminal_pent_tau126_2`,
  `terminal_pent_tau135_2`; `7997589055`, `2565248885`, `2320951108`, `5429238960`).
* `pent_top`: the first ear has first edge `2.52` and `delta ≥ 20` (`terminal_pent_tau126_2h0`;
  `1948775510`, `5708641738`).
* `pent_d20`: the first ear has `delta = 20` (`terminal_pent_tau126_delta20`; `1008824382`,
  `1586903463`, `8875146520`).
* `terminal_pent_taum`.
-/
import KeplerSample.PentEar

namespace Kepler.Sample
open Set Function Real

/-- `terminal_pent_taum126_012`. -/
theorem pent_012 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y5 y6 u v : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (b6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000)
    (_bu : 2 ≤ u ∧ u ≤ 63 / 25) (bv : 2 ≤ v ∧ v ≤ 63 / 25)
    (hu : 3 / 25 ≤ earT u y1 y2 y6) (hv : 0 ≤ earD v y1 y3 y5) :
    77 / 125 < earT u y1 y2 y6 + Flyspeck.taum y1 y2 y3 2 y5 y6 + earT v y1 y3 y5 := by
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  have c5 : 301 / 100 ≤ y5 ∧ y5 ≤ 783 / 200 := ⟨b5.1, by linarith [b5.2]⟩
  obtain ⟨w, bw, w3, w4, w5⟩ := ear_min tm le_rfl bv b1 b3 b5 hv
  have k0 := tm.i3665919985 y1 y2 y3 2 y5 y6
  simp only [Flyspeck.ineq] at k0
  have k0 := k0 b1 b2 b3 t2 b5 b6
  by_cases hpos : 0 ≤ earT v y1 y3 y5
  · linarith
  rcases w5 with rfl | rfl | h | h
  · have key := tm.i7903347843 y1 y3 y2 2 y6 y5
    simp only [Flyspeck.ineq, Flyspeck.y_of_x, Flyspeck.Derive.sol0_eq] at key
    have key := key b1 b3 b2 t2 b6 b5
    rw [mud126 _ _ _ (by linarith [b1.1]) (by linarith [b3.1]) w3, taum_sym] at key
    have e := earT_eq 2 y1 y3 y5
    rw [flat_term_two] at e
    linarith
  · linarith [earT_top_nonneg y5 b1.2 b3.2]
  · have key := tm.i5546286427 y1 y3 y2 2 y6 y5
    simp only [Flyspeck.ineq, Flyspeck.y_of_x, four_h0] at key
    have key := key b1 b3 b2 t2 b6 b5
    rw [flat2_126 tm _ _ _ bw b1 b3 c5 h.symm (by norm_num), d126, taum_sym] at key
    have hm := ear_mono tm bw bw.2 b1 b3 c5 (by linarith)
    have hf := earT_ge_flat y5 bw.2 b1.2 b3.2
    rcases key with k | k
    · linarith
    · linarith
  · linarith

/-- `terminal_pent_tau135_012`. -/
theorem pent_012' (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y5 y6 u v : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (b6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000)
    (bu : 2 ≤ u ∧ u ≤ 63 / 25) (bv : 2 ≤ v ∧ v ≤ 63 / 25)
    (hv : 3 / 25 ≤ earT v y1 y3 y5) (hu : 0 ≤ earD u y1 y2 y6) :
    77 / 125 < earT u y1 y2 y6 + Flyspeck.taum y1 y2 y3 2 y5 y6 + earT v y1 y3 y5 := by
  have := pent_012 tm b1 b3 b2 b6 b5 bv bu hv hu
  rw [taum_sym] at this
  linarith

/-- `terminal_pent_tau126_2`. -/
theorem pent_2 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y5 y6 v : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (b6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000)
    (bv : 2 ≤ v ∧ v ≤ 63 / 25) (hu : 0 ≤ earD 2 y1 y2 y6) (hv : 0 ≤ earD v y1 y3 y5) :
    77 / 125 < earT 2 y1 y2 y6 + Flyspeck.taum y1 y2 y3 2 y5 y6 + earT v y1 y3 y5 := by
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  have c5 : 301 / 100 ≤ y5 ∧ y5 ≤ 783 / 200 := ⟨b5.1, by linarith [b5.2]⟩
  have h1 : 0 ≤ y1 := by linarith [b1.1]
  have h2 : 0 ≤ y2 := by linarith [b2.1]
  have h3 : 0 ≤ y3 := by linarith [b3.1]
  obtain ⟨w, bw, w3, w4, w5⟩ := ear_min tm le_rfl bv b1 b3 b5 hv
  by_cases h12 : 3 / 25 ≤ earT w y1 y3 y5
  · have := pent_012' tm b1 b2 b3 b5 b6 ⟨le_rfl, by norm_num⟩ bw h12 hu
    linarith
  have eu := earT_eq 2 y1 y2 y6
  rw [flat_term_two] at eu
  rcases w5 with rfl | rfl | h | h
  · have key := tm.i7997589055 y1 y2 y3 2 y5 y6
    simp only [Flyspeck.ineq, Flyspeck.y_of_x, Flyspeck.Derive.sol0_eq] at key
    have key := key b1 b2 b3 t2 b5 b6
    rw [mud126 _ _ _ h1 h2 hu, mud135 _ _ _ h1 h3 w3] at key
    have e := earT_eq 2 y1 y3 y5
    rw [flat_term_two] at e
    linarith
  · by_cases h20 : 20 ≤ earD (63 / 25) y1 y3 y5
    · have key := tm.i2320951108 y1 y3 y2 2 y6 y5
      simp only [Flyspeck.ineq, Flyspeck.y_of_x, Flyspeck.Derive.sol0_eq] at key
      have key := key b1 b3 b2 t2 b6 b5
      rw [mud135 _ _ _ h1 h2 hu, taum_sym] at key
      linarith [earT_top_053 b1.2 b3.2 h20]
    · have key := tm.i5429238960 y1 y3 y2 2 y6 y5
      simp only [Flyspeck.ineq, Flyspeck.y_of_x, Flyspeck.Derive.sol0_eq, four_h0] at key
      have key := key b1 b3 b2 t2 b6 b5
      rw [d126, mud135 _ _ _ h1 h2 hu, taum_sym] at key
      rcases key with k | k
      · linarith
      · linarith [earT_top_nonneg y5 b1.2 b3.2]
  · have key := tm.i2565248885 y1 y3 y2 2 y6 y5
    simp only [Flyspeck.ineq, Flyspeck.y_of_x, Flyspeck.Derive.sol0_eq, four_h0] at key
    have key := key b1 b3 b2 t2 b6 b5
    rw [flat2_126 tm _ _ _ bw b1 b3 c5 h.symm (by norm_num), mud135 _ _ _ h1 h2 hu, d126,
      taum_sym] at key
    have hm := ear_mono tm bw bw.2 b1 b3 c5 (by linarith)
    have hf := earT_ge_flat y5 bw.2 b1.2 b3.2
    rcases key with k | k
    · linarith
    · linarith
  · exact absurd h h12

/-- `terminal_pent_tau135_2`. -/
theorem pent_2' (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y5 y6 u : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (b6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000)
    (bu : 2 ≤ u ∧ u ≤ 63 / 25) (hv : 0 ≤ earD 2 y1 y3 y5) (hu : 0 ≤ earD u y1 y2 y6) :
    77 / 125 < earT u y1 y2 y6 + Flyspeck.taum y1 y2 y3 2 y5 y6 + earT 2 y1 y3 y5 := by
  have := pent_2 tm b1 b3 b2 b6 b5 bu hv hu
  rw [taum_sym] at this
  linarith

/-- `terminal_pent_tau126_2h0`. -/
theorem pent_top (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y5 y6 v : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (b6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000)
    (bv : 2 ≤ v ∧ v ≤ 63 / 25) (hu : 20 ≤ earD (63 / 25) y1 y2 y6)
    (hv : 0 ≤ earD v y1 y3 y5) :
    77 / 125 < earT (63 / 25) y1 y2 y6 + Flyspeck.taum y1 y2 y3 2 y5 y6 + earT v y1 y3 y5 := by
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  have c5 : 301 / 100 ≤ y5 ∧ y5 ≤ 783 / 200 := ⟨b5.1, by linarith [b5.2]⟩
  have h1 : 0 ≤ y1 := by linarith [b1.1]
  have h2 : 0 ≤ y2 := by linarith [b2.1]
  have bt : (2 : ℝ) ≤ 63 / 25 ∧ (63 / 25 : ℝ) ≤ 63 / 25 := ⟨by norm_num, le_rfl⟩
  have hu0 : 0 ≤ earD (63 / 25) y1 y2 y6 := by linarith
  obtain ⟨w, bw, w3, w4, w5⟩ := ear_min tm le_rfl bv b1 b3 b5 hv
  by_cases h12 : 3 / 25 ≤ earT w y1 y3 y5
  · have := pent_012' tm b1 b2 b3 b5 b6 bt bw h12 hu0
    linarith
  have hu53 := earT_top_053 b1.2 b2.2 hu
  rcases w5 with rfl | rfl | h | h
  · have := pent_2' tm b1 b2 b3 b5 b6 bt w3 hu0
    linarith
  · by_cases h20 : 20 ≤ earD (63 / 25) y1 y3 y5
    · have k0 := tm.i3665919985 y1 y2 y3 2 y5 y6
      simp only [Flyspeck.ineq] at k0
      have k0 := k0 b1 b2 b3 t2 b5 b6
      linarith [earT_top_053 b1.2 b3.2 h20]
    · have key := tm.i5708641738 y1 y3 y2 2 y6 y5
      simp only [Flyspeck.ineq, Flyspeck.y_of_x, four_h0] at key
      have key := key b1 b3 b2 t2 b6 b5
      rw [d126, taum_sym] at key
      rcases key with k | k
      · linarith [earT_top_nonneg y5 b1.2 b3.2]
      · linarith
  · have key := tm.i1948775510 y1 y3 y2 2 y6 y5
    simp only [Flyspeck.ineq, Flyspeck.y_of_x, two_h0_eq, four_h0] at key
    have key := key b1 b3 b2 t2 b6 b5
    rw [flat2_126 tm _ _ _ bw b1 b3 c5 h.symm (by norm_num), mud135 _ _ _ h1 h2 hu0, d135, d126,
      taum_sym] at key
    have eu := earT_eq (63 / 25) y1 y2 y6
    rw [flat_term_top] at eu
    have hm := ear_mono tm bw bw.2 b1 b3 c5 (by linarith)
    have hf := earT_ge_flat y5 bw.2 b1.2 b3.2
    rcases key with k | k | k
    · linarith
    · linarith
    · linarith
  · exact absurd h h12

/-- `terminal_pent_tau126_delta20`. -/
theorem pent_d20 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y5 y6 u v : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (b6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000)
    (bu : 2 ≤ u ∧ u ≤ 63 / 25) (bv : 2 ≤ v ∧ v ≤ 63 / 25)
    (hu : earD u y1 y2 y6 = 20) (hv : 0 ≤ earD v y1 y3 y5) :
    77 / 125 < earT u y1 y2 y6 + Flyspeck.taum y1 y2 y3 2 y5 y6 + earT v y1 y3 y5 := by
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  have c5 : 301 / 100 ≤ y5 ∧ y5 ≤ 783 / 200 := ⟨b5.1, by linarith [b5.2]⟩
  have c6 : 301 / 100 ≤ y6 ∧ y6 ≤ 783 / 200 := ⟨b6.1, by linarith [b6.2]⟩
  have h1 : 0 ≤ y1 := by linarith [b1.1]
  have h3 : 0 ≤ y3 := by linarith [b3.1]
  have hu0 : 0 ≤ earD u y1 y2 y6 := by rw [hu]; norm_num
  obtain ⟨w, bw, w3, w4, w5⟩ := ear_min tm le_rfl bv b1 b3 b5 hv
  by_cases h12 : 3 / 25 ≤ earT w y1 y3 y5
  · have := pent_012' tm b1 b2 b3 b5 b6 bu bw h12 hu0
    linarith
  have H : earD (63 / 25) y1 y2 y6 ≤ 20 := by
    have := ear_mono tm bu bu.2 b1 b2 c6 (by rw [hu])
    linarith
  rcases w5 with rfl | rfl | h | h
  · have := pent_2' tm b1 b2 b3 b5 b6 bu w3 hu0
    linarith
  · by_cases h20 : earD (63 / 25) y1 y3 y5 ≤ 20
    · have key := tm.i1586903463 y1 y3 y2 2 y6 y5
      simp only [Flyspeck.ineq, Flyspeck.y_of_x, four_h0] at key
      have key := key b1 b3 b2 t2 b6 b5
      rw [flat2_135 tm _ _ _ bu b1 b2 c6 hu le_rfl, d135, d126, taum_sym] at key
      have hs := earT_sqrt20 bu.2 b1.2 b2.2 hu
      have ht := earT_top_nonneg y5 b1.2 b3.2
      rcases key with k | k | k | k
      · linarith
      · linarith
      · linarith
      · linarith
    · have key := tm.i8875146520 y1 y3 y2 2 y6 y5
      simp only [Flyspeck.ineq, Flyspeck.y_of_x, two_h0_eq, four_h0] at key
      have key := key b1 b3 b2 t2 b6 b5
      rw [flat2_135 tm _ _ _ bu b1 b2 c6 hu le_rfl, mud126 _ _ _ h1 h3 w3, d135, d126,
        taum_sym] at key
      have hs := earT_sqrt20 bu.2 b1.2 b2.2 hu
      have e := earT_eq (63 / 25) y1 y3 y5
      rw [flat_term_top] at e
      rcases key with k | k | k
      · linarith
      · linarith
      · linarith
  · have key := tm.i1008824382 y1 y3 y2 2 y6 y5
    simp only [Flyspeck.ineq, Flyspeck.y_of_x, four_h0] at key
    have key := key b1 b3 b2 t2 b6 b5
    rw [flat2_135 tm _ _ _ bu b1 b2 c6 hu le_rfl,
      flat2_126 tm _ _ _ bw b1 b3 c5 h.symm (by norm_num), d135, d126, taum_sym] at key
    have hc := earT_combine bu.2 b1.2 b2.2 hu
    have hm := ear_mono tm bw bw.2 b1 b3 c5 (by linarith)
    have hf := earT_ge_flat y5 bw.2 b1.2 b3.2
    rcases key with k | k | k
    · linarith
    · linarith
    · linarith
  · exact absurd h h12

/-- `terminal_pent_taum`: the inequality of the terminal pentagon, when the ear on the edge `y6`
has `delta ≥ 20`. -/
theorem terminal_pent_taum (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y5 y6 u v : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (b6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000)
    (bu : 2 ≤ u ∧ u ≤ 63 / 25) (bv : 2 ≤ v ∧ v ≤ 63 / 25)
    (hu : 20 ≤ Flyspeck.delta_y u y1 y2 y6 2 2) (hv : 0 ≤ Flyspeck.delta_y v y1 y3 y5 2 2) :
    77 / 125 < Flyspeck.taum u y1 y2 y6 2 2 + Flyspeck.taum y1 y2 y3 2 y5 y6 +
      Flyspeck.taum v y1 y3 y5 2 2 := by
  rw [delta_y_ear] at hu hv
  have c5 : 301 / 100 ≤ y5 ∧ y5 ≤ 783 / 200 := ⟨b5.1, by linarith [b5.2]⟩
  have c6 : 301 / 100 ≤ y6 ∧ y6 ≤ 783 / 200 := ⟨b6.1, by linarith [b6.2]⟩
  have e1 := earT_le_taum tm bu b1 b2 c6 (by linarith)
  have e2 := earT_le_taum tm bv b1 b3 c5 hv
  obtain ⟨w, bw, w3, w4, w5⟩ := ear_min tm (by norm_num : (0 : ℝ) ≤ 20) bu b1 b2 b6 hu
  suffices 77 / 125 < earT w y1 y2 y6 + Flyspeck.taum y1 y2 y3 2 y5 y6 + earT v y1 y3 y5 by
    linarith
  rcases w5 with rfl | rfl | h | h
  · exact pent_2 tm b1 b2 b3 b5 b6 bv (by linarith) hv
  · exact pent_top tm b1 b2 b3 b5 b6 bv w3 hv
  · exact pent_d20 tm b1 b2 b3 b5 b6 bw bv h.symm hv
  · exact pent_012 tm b1 b2 b3 b5 b6 bw bv h hv

end Kepler.Sample
