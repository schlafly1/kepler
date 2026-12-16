/-
Sample port: the minimizer of `taud` in its first variable (`taud_minimizer` and
`taud_minimizer_cases` of `local/pent_hex.hl`), for the terminal pentagon and hexagon.

* `sqrt_min_cond`: the first and second order conditions at a local minimum of a function
  `L + √D * M`, where `L` and `M` have constant derivatives. Flyspeck derives them from explicit
  derivatives of `taud` and a second derivative test (`SECOND_DERIVATIVE_TEST`).
* `sqrt_minimizer`: such a function has a minimizer on `[a, b] ∩ {d ≤ D}`, and the minimizer is an
  endpoint, or has `D = d`, or satisfies the two conditions.
* `delta_sq_hasDerivAt`, `delta_sq_hasDerivAt2`: the derivatives of `delta_y` in its first variable.
* `taud_minimizer`: the statement for `taud`, with the numerators `taud_D1_num_x` and
  `taud_D2_num_x` of the inequalities.
* `taud_minimizer_pent`: `taud_minimizer_terminal_pent_cases`, where the inequalities `1347067436`
  and `6601228004` replace the critical point by `taud ≥ 0.12`.
-/
import KeplerSample.Owzlkvy

namespace Kepler.Sample
open Set Function Real Filter Topology

/-- At a local minimum of `L + √D * M` with `D > 0`, the numerator of the first derivative
vanishes and the numerator of the second derivative is not negative. -/
theorem sqrt_min_cond {L M D D1 D2 : ℝ → ℝ} {c m z : ℝ}
    (hL : ∀ q, HasDerivAt L c q) (hM : ∀ q, HasDerivAt M m q)
    (hD : ∀ q, HasDerivAt D (D1 q) q) (hD1 : ∀ q, HasDerivAt D1 (D2 q) q)
    (hz : 0 < D z) (hmin : IsLocalMin (fun q => L q + √(D q) * M q) z) :
    m * D z + 1 / 2 * M z * D1 z + c * √(D z) = 0 ∧
      0 ≤ m * D z * D1 z - 1 / 4 * M z * (D1 z * D1 z) + 1 / 2 * M z * D z * D2 z := by
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun q => (hD q).continuousAt
  have hU : IsOpen {q | 0 < D q} := isOpen_lt continuous_const hDc
  have hT' : ∀ q, 0 < D q → HasDerivAt (fun q => L q + √(D q) * M q)
      ((m * D q + 1 / 2 * M q * D1 q + c * √(D q)) / √(D q)) q := by
    intro q hq
    have hs : 0 < √(D q) := sqrt_pos.2 hq
    have e : D q = √(D q) * √(D q) := (mul_self_sqrt hq.le).symm
    have h1 := (hL q).add (((hD q).sqrt hq.ne').mul (hM q))
    convert h1 using 1
    generalize √(D q) = s at hs e ⊢
    rw [e]; field_simp; ring
  have hs : 0 < √(D z) := sqrt_pos.2 hz
  have e : D z = √(D z) * √(D z) := (mul_self_sqrt hz.le).symm
  have h0 : m * D z + 1 / 2 * M z * D1 z + c * √(D z) = 0 := by
    have := hmin.hasDerivAt_eq_zero (hT' z hz)
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h hs.ne'
  refine ⟨h0, ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  have hN := (((hD z).const_mul m).add (((hM z).const_mul (1 / 2)).mul (hD1 z))).add
    (((hD z).sqrt hz.ne').const_mul c)
  have hFd : HasDerivAt (fun q => (m * D q + 1 / 2 * M q * D1 q + c * √(D q)) / √(D q))
      (((m * D1 z + (1 / 2 * m * D1 z + 1 / 2 * M z * D2 z) + c * (D1 z / (2 * √(D z)))) * √(D z) -
        (m * D z + 1 / 2 * M z * D1 z + c * √(D z)) * (D1 z / (2 * √(D z)))) / √(D z) ^ 2) z :=
    hN.div ((hD z).sqrt hz.ne') hs.ne'
  have hev : deriv (fun q => L q + √(D q) * M q) =ᶠ[𝓝 z]
      fun q => (m * D q + 1 / 2 * M q * D1 q + c * √(D q)) / √(D q) := by
    filter_upwards [hU.mem_nhds hz] with q hq using (hT' q hq).deriv
  have hdd : deriv (deriv (fun q => L q + √(D q) * M q)) z =
      (m * D z * D1 z - 1 / 4 * M z * (D1 z * D1 z) + 1 / 2 * M z * D z * D2 z) / √(D z) ^ 3 := by
    rw [hev.deriv_eq, hFd.deriv]
    generalize √(D z) = s at hs e ⊢
    rw [e]; field_simp; ring
  have hlt : deriv (deriv (fun q => L q + √(D q) * M q)) z < 0 := by
    rw [hdd]; exact div_neg_of_neg_of_pos hneg (by positivity)
  have hmax := isLocalMax_of_deriv_deriv_neg hlt hmin.deriv_eq_zero (hT' z hz).continuousAt
  have hconst : (fun q => L q + √(D q) * M q) =ᶠ[𝓝 z] fun _ => L z + √(D z) * M z := by
    filter_upwards [hmin, hmax] with q h1 h2 using le_antisymm h2 h1
  have := hconst.deriv.deriv_eq
  simp at this
  linarith

/-- A function `L + √D * M` has a minimizer on `[a, b] ∩ {d ≤ D}`; it is an endpoint, or has
`D = d`, or satisfies the first and second order conditions. -/
theorem sqrt_minimizer {L M D D1 D2 : ℝ → ℝ} {c m a b d : ℝ}
    (hL : ∀ q, HasDerivAt L c q) (hM : ∀ q, HasDerivAt M m q)
    (hD : ∀ q, HasDerivAt D (D1 q) q) (hD1 : ∀ q, HasDerivAt D1 (D2 q) q)
    (hd : 0 ≤ d) (hne : ∃ q, a ≤ q ∧ q ≤ b ∧ d ≤ D q) :
    ∃ z, a ≤ z ∧ z ≤ b ∧ d ≤ D z ∧
      (∀ q, a ≤ q → q ≤ b → d ≤ D q → L z + √(D z) * M z ≤ L q + √(D q) * M q) ∧
      (z = a ∨ z = b ∨ d = D z ∨
        (m * D z + 1 / 2 * M z * D1 z + c * √(D z) = 0 ∧
          0 ≤ m * D z * D1 z - 1 / 4 * M z * (D1 z * D1 z) + 1 / 2 * M z * D z * D2 z)) := by
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun q => (hD q).continuousAt
  have hLc : Continuous L := continuous_iff_continuousAt.2 fun q => (hL q).continuousAt
  have hMc : Continuous M := continuous_iff_continuousAt.2 fun q => (hM q).continuousAt
  have hTc : Continuous fun q => L q + √(D q) * M q :=
    hLc.add ((continuous_sqrt.comp hDc).mul hMc)
  have hS : IsCompact (Icc a b ∩ {q | d ≤ D q}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hDc)
  obtain ⟨q0, hq1, hq2, hq3⟩ := hne
  obtain ⟨z, hzS, hmin⟩ := hS.exists_isMinOn ⟨q0, ⟨hq1, hq2⟩, hq3⟩ hTc.continuousOn
  refine ⟨z, hzS.1.1, hzS.1.2, hzS.2, fun q h1 h2 h3 => isMinOn_iff.1 hmin q ⟨⟨h1, h2⟩, h3⟩, ?_⟩
  by_cases hza : z = a
  · exact Or.inl hza
  by_cases hzb : z = b
  · exact Or.inr (Or.inl hzb)
  by_cases hzd : d = D z
  · exact Or.inr (Or.inr (Or.inl hzd))
  refine Or.inr (Or.inr (Or.inr ?_))
  have h1 : a < z := lt_of_le_of_ne hzS.1.1 (Ne.symm hza)
  have h2 : z < b := lt_of_le_of_ne hzS.1.2 hzb
  have h3 : d < D z := lt_of_le_of_ne hzS.2 hzd
  have hloc : IsLocalMin (fun q => L q + √(D q) * M q) z := by
    filter_upwards [(isOpen_Ioo.inter (isOpen_lt continuous_const hDc)).mem_nhds
      (show z ∈ Ioo a b ∩ {q | d < D q} from ⟨⟨h1, h2⟩, h3⟩)] with q hq
    exact isMinOn_iff.1 hmin q ⟨⟨hq.1.1.le, hq.1.2.le⟩, show d ≤ D q from le_of_lt hq.2⟩
  exact sqrt_min_cond hL hM hD hD1 (lt_of_le_of_lt hd h3) hloc

/-! ### The derivatives of `delta` -/

theorem delta_sq_hasDerivAt (x2 x3 x4 x5 x6 q : ℝ) :
    HasDerivAt (fun q => FS.delta_x (q * q) x2 x3 x4 x5 x6)
      (FS.delta_x1 (q * q) x2 x3 x4 x5 x6 * 2 * q) q := by
  have e : (fun q : ℝ => FS.delta_x (q * q) x2 x3 x4 x5 x6) = fun q =>
      (-x4) * q ^ 4 + FS.delta_x1 0 x2 x3 x4 x5 x6 * q ^ 2 + FS.delta_x 0 x2 x3 x4 x5 x6 := by
    funext q; unfold FS.delta_x FS.delta_x1; ring
  rw [e]
  have := (((hasDerivAt_pow 4 q).const_mul (-x4)).add
    ((hasDerivAt_pow 2 q).const_mul (FS.delta_x1 0 x2 x3 x4 x5 x6))).add_const
    (FS.delta_x 0 x2 x3 x4 x5 x6)
  convert this using 1
  unfold FS.delta_x1; norm_num; ring

theorem delta_sq_hasDerivAt2 (x2 x3 x4 x5 x6 q : ℝ) :
    HasDerivAt (fun q => FS.delta_x1 (q * q) x2 x3 x4 x5 x6 * 2 * q)
      ((-8) * (q * q) * x4 + FS.delta_x1 (q * q) x2 x3 x4 x5 x6 * 2) q := by
  have e : (fun q : ℝ => FS.delta_x1 (q * q) x2 x3 x4 x5 x6 * 2 * q) = fun q =>
      (-4 * x4) * q ^ 3 + (2 * FS.delta_x1 0 x2 x3 x4 x5 x6) * q := by
    funext q; unfold FS.delta_x1; ring
  rw [e]
  have := ((hasDerivAt_pow 3 q).const_mul (-4 * x4)).add
    ((hasDerivAt_id' q).const_mul (2 * FS.delta_x1 0 x2 x3 x4 x5 x6))
  convert this using 1
  unfold FS.delta_x1; norm_num; ring

theorem flat_term_hasDerivAt (q : ℝ) : HasDerivAt FS.flat_term (FS.sol0 / (52 / 100)) q := by
  have e : FS.flat_term = fun q => FS.sol0 / (52 / 100) * q + FS.flat_term 0 := by
    funext q; unfold FS.flat_term; ring
  rw [e]
  have := ((hasDerivAt_id' q).const_mul (FS.sol0 / (52 / 100))).add_const (FS.flat_term 0)
  convert this using 1
  ring

theorem mu_y_hasDerivAt (y2 y3 q : ℝ) :
    HasDerivAt (fun q => FS.mu_y q y2 y3) (-(7 / 100)) q := by
  have e : (fun q => FS.mu_y q y2 y3) = fun q => -(7 / 100) * q + FS.mu_y 0 y2 y3 := by
    funext q; unfold FS.mu_y; ring
  rw [e]
  have := ((hasDerivAt_id' q).const_mul (-(7 / 100 : ℝ))).add_const (FS.mu_y 0 y2 y3)
  convert this using 1
  ring

/-! ### The minimizer of `taud` -/

/-- `taud_minimizer` and `taud_minimizer_cases`: on `[a, b] ∩ {d ≤ delta_y}` the function `taud`
of the first variable has a minimizer, which is an endpoint, or has `delta_y = d`, or is a critical
point with second derivative not negative. -/
theorem taud_minimizer {a b d y2 y3 y4 y5 y6 : ℝ} (ha : 0 ≤ a) (h2 : 0 ≤ y2) (h3 : 0 ≤ y3)
    (hd : 0 ≤ d) (hne : ∃ q, a ≤ q ∧ q ≤ b ∧ d ≤ Flyspeck.delta_y q y2 y3 y4 y5 y6) :
    ∃ z, a ≤ z ∧ z ≤ b ∧ d ≤ Flyspeck.delta_y z y2 y3 y4 y5 y6 ∧
      (∀ q, a ≤ q → q ≤ b → d ≤ Flyspeck.delta_y q y2 y3 y4 y5 y6 →
        Flyspeck.taud_x (z * z) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ≤
          Flyspeck.taud_x (q * q) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) ∧
      (z = a ∨ z = b ∨ d = Flyspeck.delta_y z y2 y3 y4 y5 y6 ∨
        (Flyspeck.taud_D1_num_x (z * z) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = 0 ∧
          0 ≤ Flyspeck.taud_D2_num_x (z * z) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
            (y6 * y6))) := by
  have dy : ∀ q, Flyspeck.delta_y q y2 y3 y4 y5 y6 =
      FS.delta_x (q * q) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    intro q; unfold Flyspeck.delta_y; rw [Flyspeck.Derive.delta_x_eq]
  simp only [dy] at hne ⊢
  have ht : ∀ q, 0 ≤ q →
      0 ≤ FS.delta_x (q * q) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) →
      Flyspeck.taud_x (q * q) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
        FS.flat_term q + √(FS.delta_x (q * q) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
          FS.mu_y q y2 y3 := by
    intro q hq hD
    rw [Flyspeck.Derive.taud_eq (mul_self_nonneg q) (mul_self_nonneg y2) (mul_self_nonneg y3) hD]
    unfold FS.taud_x
    rw [sqrt_mul_self hq, sqrt_mul_self h2, sqrt_mul_self h3]
  obtain ⟨z, hz1, hz2, hz3, hz4, hz5⟩ := sqrt_minimizer (L := FS.flat_term)
    (M := fun q => FS.mu_y q y2 y3) flat_term_hasDerivAt (mu_y_hasDerivAt y2 y3)
    (delta_sq_hasDerivAt (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (delta_sq_hasDerivAt2 (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) hd hne
  have hz0 : 0 ≤ z := le_trans ha hz1
  refine ⟨z, hz1, hz2, hz3, ?_, ?_⟩
  · intro q h1 h2' h3'
    rw [ht z hz0 (le_trans hd hz3), ht q (le_trans ha h1) (le_trans hd h3')]
    exact hz4 q h1 h2' h3'
  · rcases hz5 with h | h | h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · rw [Flyspeck.Derive.taud_D1_eq (mul_self_nonneg z) (mul_self_nonneg y2)
          (mul_self_nonneg y3) (le_trans hd hz3)]
        unfold FS.taud_D1_num_x FS.tdp FS.mu6_x
        rw [sqrt_mul_self hz0, sqrt_mul_self h2, sqrt_mul_self h3]
        unfold FS.mu_y at h
        linarith
      · rw [Flyspeck.Derive.taud_D2_eq _ _ _ (mul_self_nonneg z) (mul_self_nonneg y2)
          (mul_self_nonneg y3)]
        unfold FS.taud_D2_num_x FS.tdp FS.tdpp FS.mu6_x
        rw [sqrt_mul_self hz0, sqrt_mul_self h2, sqrt_mul_self h3]
        unfold FS.mu_y at h'
        linarith

/-- `taud_minimizer_terminal_pent_cases`: for the ear of the terminal pentagon, the minimizer has
first edge `2` or `2.52`, or `delta_y = d`, or `taud ≥ 0.12` there (the inequalities `1347067436`
and `6601228004`). -/
theorem taud_minimizer_pent (tm : Flyspeck.P_main_nonlinear_terminal_v11) {d y1 y2 y3 y4 : ℝ}
    (hd : 0 ≤ d) (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (b4 : 301 / 100 ≤ y4 ∧ y4 ≤ 3237 / 1000)
    (hD : d ≤ Flyspeck.delta_y y1 y2 y3 y4 2 2) :
    ∃ z, 2 ≤ z ∧ z ≤ 63 / 25 ∧ d ≤ Flyspeck.delta_y z y2 y3 y4 2 2 ∧
      Flyspeck.taud_x (z * z) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) ≤
        Flyspeck.taud_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) ∧
      (z = 2 ∨ z = 63 / 25 ∨ d = Flyspeck.delta_y z y2 y3 y4 2 2 ∨
        3 / 25 ≤ Flyspeck.taud_x (z * z) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2)) := by
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  obtain ⟨z, z1, z2, z3, z4, z5⟩ := taud_minimizer (a := 2) (b := 63 / 25) (y4 := y4) (y5 := 2)
    (y6 := 2) (by norm_num) (by linarith [b2.1]) (by linarith [b3.1]) hd ⟨y1, b1.1, b1.2, hD⟩
  refine ⟨z, z1, z2, z3, z4 y1 b1.1 b1.2 hD, ?_⟩
  rcases z5 with h | h | h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ?_))
    by_cases h20 : Flyspeck.delta_y z y2 y3 y4 2 2 < 20
    · have key := tm.i6601228004 z y2 y3 y4 2 2
      simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
      rcases key ⟨z1, z2⟩ b2 b3 b4 t2 t2 with k | k | k <;> linarith
    · have key := tm.i1347067436 z y2 y3 y4 2 2
      simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
      rcases key ⟨z1, z2⟩ b2 b3 b4 t2 t2 with k | k | k | k | k
      · linarith
      · linarith
      · linarith
      · exact k.le
      · exact absurd k h20

end Kepler.Sample
