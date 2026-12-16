/-
Sample port: the ears of the terminal hexagon (`local/pent_hex.hl`,
`taud_minimizer_terminal_hex_cases`, `taud_mu_clauses`, `terminal_hex_234_reduction`,
`REAL_WLOG_S3_SIMPLEX`, `ineq_sym_s3`, and the evaluations `nonfunctional_*`).

The hexagon is a triangle with edges `y4 y5 y6` in `[3.01, 3.915]` and an ear on each edge.

* `ear_min_hex`: an ear with `taum < 0` has `taud` at least that of an ear with first edge `2`
  or with `delta = 0` (the inequalities `6877738680`, `9692636487`).
* `hexOK i a b c v`: the number `v` is a lower bound of kind `i` of the ear on the edge `c` with
  ends `a b`.  The five kinds are those of the inequalities `7550003505`: `delta = 0`; zero;
  and first edge `2` with `delta ≥ 100`, `16 ≤ delta ≤ 100`, `delta ≤ 16`.
* `ear_cases`: `taum` of an ear is more than a number that is less than all the bounds
  (`terminal_hex_234_reduction`).
* `HexS i j k`: the inequality of the triangle with the bounds of kinds `i j k` of the three
  ears; `hexS_23`, `hexS_12`, `hexS_13`: its symmetries; `sort3`, `untie`: it is enough to have
  it for `i ≤ j ≤ k`, with the edges of ears of the same kind in order.
* `hcore0`, ..., `hcore4`, and the evaluations of the functions of the inequalities.
-/
import KeplerSample.PentEar
import KeplerSample.TriTerminal

namespace Kepler.Sample
open Set Function Real

/-! ### The minimizer -/

/-- `taud_minimizer_terminal_hex_cases`. -/
theorem ear_min_hex (tm : Flyspeck.P_main_nonlinear_terminal_v11) {z a b c : ℝ}
    (bz : 2 ≤ z ∧ z ≤ 63 / 25) (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25)
    (bc : 301 / 100 ≤ c ∧ c ≤ 783 / 200) (hD : 0 ≤ earD z a b c)
    (hneg : Flyspeck.taum z a b c 2 2 < 0) :
    ∃ w, (2 ≤ w ∧ w ≤ 63 / 25) ∧ 0 ≤ earD w a b c ∧ earT w a b c ≤ earT z a b c ∧
      (w = 2 ∨ earD w a b c = 0) := by
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  have ha : 0 ≤ a := by linarith [ba.1]
  have hb : 0 ≤ b := by linarith [bb.1]
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := taud_minimizer (a := 2) (b := 63 / 25) (d := 0) (y2 := a)
    (y3 := b) (y4 := c) (y5 := 2) (y6 := 2) (by norm_num) ha hb le_rfl
    ⟨z, bz.1, bz.2, by rw [delta_y_ear]; exact hD⟩
  have w4' := w4 z bz.1 bz.2 (by rw [delta_y_ear]; exact hD)
  have w3' : 0 ≤ earD w a b c := by rw [← delta_y_ear]; exact w3
  rw [taud_ear (by linarith) ha hb w3', taud_ear (by linarith [bz.1]) ha hb hD] at w4'
  have hz := earT_le_taum tm bz ba bb bc hD
  refine ⟨w, ⟨w1, w2⟩, w3', w4', ?_⟩
  rcases w5 with h | h | h | ⟨h, h'⟩
  · exact Or.inl h
  · exfalso
    subst h
    linarith [earT_top_nonneg c ba.2 bb.2]
  · right
    rw [← delta_y_ear]
    exact h.symm
  · exfalso
    by_cases h15 : Flyspeck.delta_y w a b c 2 2 < 15
    · have key := tm.i9692636487 w a b c 2 2
      simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
      rcases key ⟨w1, w2⟩ ba bb bc t2 t2 with (k | k) | k <;> linarith
    · have key := tm.i6877738680 w a b c 2 2
      simp only [Flyspeck.ineq, Flyspeck.y_of_x] at key
      rcases key ⟨w1, w2⟩ ba bb bc t2 t2 with k | k | k | k | k
      · linarith
      · linarith
      · linarith
      · rw [taud_ear (by linarith) ha hb w3'] at k
        linarith
      · exact absurd k h15

/-! ### The five kinds of bounds -/

/-- The bounds of the ear on the edge `c` with ends `a b`. -/
def hexOK : ℕ → ℝ → ℝ → ℝ → ℝ → Prop
  | 0, a, b, c, v => ∃ w, (2 ≤ w ∧ w ≤ 63 / 25) ∧ earD w a b c = 0 ∧ v = FS.flat_term w
  | 1, _, _, _, v => v = 0
  | 2, a, b, c, v => 100 ≤ earD 2 a b c ∧ v = FS.mu_y 2 a b * √(earD 2 a b c) - FS.sol0
  | 3, a, b, c, v => 16 ≤ earD 2 a b c ∧ earD 2 a b c ≤ 100 ∧
      v = FS.mu_y 2 a b * (1 / 14 * (earD 2 a b c - 16) + 4) - FS.sol0
  | 4, a, b, c, v => 0 ≤ earD 2 a b c ∧ earD 2 a b c ≤ 16 ∧ v = -FS.sol0
  | _, _, _, _, _ => False

theorem hexOK_ge {i : ℕ} (h : 5 ≤ i) (a b c v : ℝ) : ¬ hexOK i a b c v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp only [hexOK, not_false_eq_true]

theorem earD_comm (z a b c : ℝ) : earD z a b c = earD z b a c := by
  unfold earD FS.delta_x; ring

theorem hexOK_comm {i : ℕ} {a b c v : ℝ} (h : hexOK i a b c v) : hexOK i b a c v := by
  have e : ∀ z, earD z a b c = earD z b a c := fun z => earD_comm z a b c
  have m : FS.mu_y 2 a b = FS.mu_y 2 b a := by unfold FS.mu_y; ring
  rcases i with _ | _ | _ | _ | _ | n
  · obtain ⟨w, bw, h0, hv⟩ := h
    exact ⟨w, bw, by rw [← e]; exact h0, hv⟩
  · exact h
  · obtain ⟨h1, hv⟩ := h
    exact ⟨by rw [← e]; exact h1, by rw [← e, ← m]; exact hv⟩
  · obtain ⟨h1, h2, hv⟩ := h
    exact ⟨by rw [← e]; exact h1, by rw [← e]; exact h2, by rw [← e, ← m]; exact hv⟩
  · obtain ⟨h1, h2, hv⟩ := h
    exact ⟨by rw [← e]; exact h1, by rw [← e]; exact h2, hv⟩
  · exact absurd h (hexOK_ge (by omega) _ _ _ _)

/-- `terminal_hex_234_reduction`, with `taud_mu_clauses`. -/
theorem ear_cases (tm : Flyspeck.P_main_nonlinear_terminal_v11) {z a b c t : ℝ}
    (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25)
    (bc : 301 / 100 ≤ c ∧ c ≤ 783 / 200) (bz : 2 ≤ z ∧ z ≤ 63 / 25) (hD : 0 ≤ earD z a b c)
    (H : ∀ i v, hexOK i a b c v → t < v) : t < Flyspeck.taum z a b c 2 2 := by
  by_cases hn : 0 ≤ Flyspeck.taum z a b c 2 2
  · have := H 1 0 rfl
    linarith
  rw [not_le] at hn
  obtain ⟨w, bw, w0, wle, wc⟩ := ear_min_hex tm bz ba bb bc hD hn
  have hz := earT_le_taum tm bz ba bb bc hD
  have hmu : 0 ≤ FS.mu_y 2 a b := mu_y_nonneg (by norm_num) ba.2 bb.2
  rcases wc with rfl | h0
  · have e : earT 2 a b c = FS.mu_y 2 a b * √(earD 2 a b c) - FS.sol0 := by
      rw [earT_eq, flat_term_two]; ring
    have hs := sqrt_nonneg (earD 2 a b c)
    have hss : √(earD 2 a b c) * √(earD 2 a b c) = earD 2 a b c := mul_self_sqrt w0
    rcases le_total (earD 2 a b c) 16 with h16 | h16
    · have := H 4 (-FS.sol0) ⟨w0, h16, rfl⟩
      nlinarith [mul_nonneg hmu hs]
    rcases le_total (earD 2 a b c) 100 with h100 | h100
    · have := H 3 _ ⟨h16, h100, rfl⟩
      have h4 : 4 ≤ √(earD 2 a b c) := by
        by_contra hc
        rw [not_le] at hc
        nlinarith
      have h10 : √(earD 2 a b c) ≤ 10 := by
        by_contra hc
        rw [not_le] at hc
        nlinarith
      have hsec : 1 / 14 * (earD 2 a b c - 16) + 4 ≤ √(earD 2 a b c) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h10)]
      have := mul_le_mul_of_nonneg_left hsec hmu
      linarith
    · have := H 2 _ ⟨h100, rfl⟩
      linarith
  · have := H 0 (FS.flat_term w) ⟨w, bw, h0, rfl⟩
    have e : earT w a b c = FS.flat_term w := by
      unfold earT
      rw [h0, sqrt_zero, zero_mul, add_zero]
    linarith

/-! ### The inequality of the triangle with three bounds, and its symmetries -/

/-- The domain of the inequalities `7550003505`. -/
def HexDom (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  (2 ≤ y1 ∧ y1 ≤ 63 / 25) ∧ (2 ≤ y2 ∧ y2 ≤ 63 / 25) ∧ (2 ≤ y3 ∧ y3 ≤ 63 / 25) ∧
    (301 / 100 ≤ y4 ∧ y4 ≤ 783 / 200) ∧ (301 / 100 ≤ y5 ∧ y5 ≤ 783 / 200) ∧
    (301 / 100 ≤ y6 ∧ y6 ≤ 783 / 200) ∧
    0 ≤ Flyspeck.eulerA_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

/-- The inequality with bounds of kinds `i j k` of the ears on the edges `y4 y6 y5`. -/
def HexS (i j k : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  ∀ v1 v2 v3, hexOK i y2 y3 y4 v1 → hexOK j y1 y2 y6 v2 → hexOK k y1 y3 y5 v3 →
    89 / 125 < Flyspeck.taum y1 y2 y3 y4 y5 y6 + v1 + v2 + v3

def HexA (i j k : ℕ) : Prop :=
  ∀ y1 y2 y3 y4 y5 y6, HexDom y1 y2 y3 y4 y5 y6 → HexS i j k y1 y2 y3 y4 y5 y6

theorem hexDom_23 {y1 y2 y3 y4 y5 y6 : ℝ} (h : HexDom y1 y2 y3 y4 y5 y6) :
    HexDom y1 y3 y2 y4 y6 y5 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := h
  refine ⟨b1, b3, b2, b4, b6, b5, ?_⟩
  have e : Flyspeck.eulerA_x (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
      Flyspeck.eulerA_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold Flyspeck.eulerA_x; ring
  rw [e]; exact hE

theorem hexDom_12 {y1 y2 y3 y4 y5 y6 : ℝ} (h : HexDom y1 y2 y3 y4 y5 y6) :
    HexDom y2 y1 y3 y5 y4 y6 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := h
  refine ⟨b2, b1, b3, b5, b4, b6, ?_⟩
  have e : Flyspeck.eulerA_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) =
      Flyspeck.eulerA_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold Flyspeck.eulerA_x; ring
  rw [e]; exact hE

theorem hexDom_13 {y1 y2 y3 y4 y5 y6 : ℝ} (h : HexDom y1 y2 y3 y4 y5 y6) :
    HexDom y3 y2 y1 y6 y5 y4 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, hE⟩ := h
  refine ⟨b3, b2, b1, b6, b5, b4, ?_⟩
  have e : Flyspeck.eulerA_x (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) =
      Flyspeck.eulerA_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold Flyspeck.eulerA_x; ring
  rw [e]; exact hE

/-- The exchange of the ears on `y6` and `y5`. -/
theorem hexS_23 {i j k : ℕ} {y1 y2 y3 y4 y5 y6 : ℝ} (h : HexS i j k y1 y2 y3 y4 y5 y6) :
    HexS i k j y1 y3 y2 y4 y6 y5 := by
  intro v1 v2 v3 h1 h2 h3
  have := h v1 v3 v2 (hexOK_comm h1) h3 h2
  rw [taum_sym]
  linarith

/-- The exchange of the ears on `y4` and `y5`. -/
theorem hexS_12 {i j k : ℕ} {y1 y2 y3 y4 y5 y6 : ℝ} (h : HexS i j k y1 y2 y3 y4 y5 y6) :
    HexS k j i y2 y1 y3 y5 y4 y6 := by
  intro v1 v2 v3 h1 h2 h3
  have := h v3 v2 v1 h3 (hexOK_comm h2) h1
  rw [taum_12]
  linarith

/-- The exchange of the ears on `y4` and `y6`. -/
theorem hexS_13 {i j k : ℕ} {y1 y2 y3 y4 y5 y6 : ℝ} (h : HexS i j k y1 y2 y3 y4 y5 y6) :
    HexS j i k y3 y2 y1 y6 y5 y4 := by
  intro v1 v2 v3 h1 h2 h3
  have := h v2 v1 v3 (hexOK_comm h2) (hexOK_comm h1) (hexOK_comm h3)
  rw [taum_13]
  linarith

theorem hexA_23 {i j k : ℕ} (h : HexA i j k) : HexA i k j :=
  fun y1 y2 y3 y4 y5 y6 dom => hexS_23 (h y1 y3 y2 y4 y6 y5 (hexDom_23 dom))

theorem hexA_12 {i j k : ℕ} (h : HexA i j k) : HexA k j i :=
  fun y1 y2 y3 y4 y5 y6 dom => hexS_12 (h y2 y1 y3 y5 y4 y6 (hexDom_12 dom))

/-- `REAL_WLOG_S3_SIMPLEX` for the kinds. -/
theorem sort3 {A : ℕ → ℕ → ℕ → Prop} (s23 : ∀ i j k, A i j k → A i k j)
    (s13 : ∀ i j k, A i j k → A k j i) (h : ∀ i j k, i ≤ j → j ≤ k → A i j k) :
    ∀ i j k, A i j k := by
  intro i j k
  rcases le_total i j with a | a <;> rcases le_total j k with b | b <;>
    rcases le_total i k with c | c
  · exact h i j k a b
  · exact h i j k a b
  · exact s23 _ _ _ (h i k j c b)
  · exact s13 _ _ _ (s23 _ _ _ (h k i j c a))
  · exact s13 _ _ _ (s23 _ _ _ (s13 _ _ _ (h j i k a c)))
  · exact s23 _ _ _ (s13 _ _ _ (h j k i b c))
  · exact s13 _ _ _ (h k j i b a)
  · exact s13 _ _ _ (h k j i b a)

/-- `ineq_sym_s3`, `ineq_sym_s2_aab`, `ineq_sym_s2_abb`: the edges of ears of the same kind can
be taken in order. -/
theorem untie {i j k : ℕ}
    (R : ∀ y1 y2 y3 y4 y5 y6, HexDom y1 y2 y3 y4 y5 y6 → (i = j → y4 ≤ y6) → (j = k → y6 ≤ y5) →
      HexS i j k y1 y2 y3 y4 y5 y6) : HexA i j k := by
  intro y1 y2 y3 y4 y5 y6 dom
  by_cases hij : i = j
  · by_cases hjk : j = k
    · subst hij
      subst hjk
      -- three ears of the same kind
      have ca : ∀ y1 y2 y3 y4 y5 y6, HexDom y1 y2 y3 y4 y5 y6 → y4 ≤ y6 → y6 ≤ y5 →
          HexS i i i y1 y2 y3 y4 y5 y6 := fun y1 y2 y3 y4 y5 y6 d p q =>
        R y1 y2 y3 y4 y5 y6 d (fun _ => p) (fun _ => q)
      have cb : ∀ y1 y2 y3 y4 y5 y6, HexDom y1 y2 y3 y4 y5 y6 → y4 ≤ y5 → y5 ≤ y6 →
          HexS i i i y1 y2 y3 y4 y5 y6 := fun y1 y2 y3 y4 y5 y6 d p q =>
        hexS_23 (ca y1 y3 y2 y4 y6 y5 (hexDom_23 d) p q)
      have cc : ∀ y1 y2 y3 y4 y5 y6, HexDom y1 y2 y3 y4 y5 y6 → y6 ≤ y4 → y4 ≤ y5 →
          HexS i i i y1 y2 y3 y4 y5 y6 := fun y1 y2 y3 y4 y5 y6 d p q =>
        hexS_13 (ca y3 y2 y1 y6 y5 y4 (hexDom_13 d) p q)
      have cd : ∀ y1 y2 y3 y4 y5 y6, HexDom y1 y2 y3 y4 y5 y6 → y6 ≤ y5 → y5 ≤ y4 →
          HexS i i i y1 y2 y3 y4 y5 y6 := fun y1 y2 y3 y4 y5 y6 d p q =>
        hexS_13 (cb y3 y2 y1 y6 y5 y4 (hexDom_13 d) p q)
      have ce : ∀ y1 y2 y3 y4 y5 y6, HexDom y1 y2 y3 y4 y5 y6 → y5 ≤ y4 → y4 ≤ y6 →
          HexS i i i y1 y2 y3 y4 y5 y6 := fun y1 y2 y3 y4 y5 y6 d p q =>
        hexS_23 (cc y1 y3 y2 y4 y6 y5 (hexDom_23 d) p q)
      have cf : ∀ y1 y2 y3 y4 y5 y6, HexDom y1 y2 y3 y4 y5 y6 → y5 ≤ y6 → y6 ≤ y4 →
          HexS i i i y1 y2 y3 y4 y5 y6 := fun y1 y2 y3 y4 y5 y6 d p q =>
        hexS_23 (cd y1 y3 y2 y4 y6 y5 (hexDom_23 d) p q)
      rcases le_total y4 y6 with a | a <;> rcases le_total y6 y5 with b | b <;>
        rcases le_total y4 y5 with c | c
      · exact ca _ _ _ _ _ _ dom a b
      · exact ca _ _ _ _ _ _ dom a b
      · exact cb _ _ _ _ _ _ dom c b
      · exact ce _ _ _ _ _ _ dom c a
      · exact cc _ _ _ _ _ _ dom a c
      · exact cd _ _ _ _ _ _ dom b c
      · exact cf _ _ _ _ _ _ dom b a
      · exact cf _ _ _ _ _ _ dom b a
    · subst hij
      rcases le_total y4 y6 with a | a
      · exact R _ _ _ _ _ _ dom (fun _ => a) (fun e => absurd e hjk)
      · exact hexS_13 (R y3 y2 y1 y6 y5 y4 (hexDom_13 dom) (fun _ => a) (fun e => absurd e hjk))
  · by_cases hjk : j = k
    · subst hjk
      rcases le_total y6 y5 with a | a
      · exact R _ _ _ _ _ _ dom (fun e => absurd e hij) (fun _ => a)
      · exact hexS_23 (R y1 y3 y2 y4 y6 y5 (hexDom_23 dom) (fun e => absurd e hij) (fun _ => a))
    · exact R _ _ _ _ _ _ dom (fun e => absurd e hij) (fun e => absurd e hjk)

/-! ### The functions of the inequalities `7550003505` -/

/-- `flat_term2_234_x_eval`. -/
theorem flat2_234 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {d z a b c : ℝ} (x1 x5 x6 : ℝ)
    (bz : 2 ≤ z ∧ z ≤ 63 / 25) (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25)
    (bc : 301 / 100 ≤ c ∧ c ≤ 783 / 200) (h : earD z a b c = d) (h20 : d ≤ 20) :
    Flyspeck.flat_term2_234_x d 4 4 x1 (a * a) (b * b) (c * c) x5 x6 = FS.flat_term z := by
  obtain ⟨e1, e2⟩ := ear_edge2 tm bz ba bb bc h h20
  rw [Flyspeck.Derive.flat_term2_234_eq x1 x5 x6 e1 (by rw [e2]; exact mul_self_nonneg z)]
  unfold FS.flat_term2_234_x
  rw [e2, sqrt_mul_self (by linarith [bz.1])]

theorem mud234 {z a b c : ℝ} (x1 x5 x6 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ earD z a b c) :
    Flyspeck.mud_234_x_v1 z 2 2 x1 (a * a) (b * b) (c * c) x5 x6 =
      FS.mu_y z a b * √(earD z a b c) := by
  have e : FS.delta_234_x (z * z) (2 * 2) (2 * 2) x1 (a * a) (b * b) (c * c) x5 x6 =
      earD z a b c := by
    unfold FS.delta_234_x earD FS.delta_x; ring
  rw [Flyspeck.Derive.mud_234_eq (mul_self_nonneg a) (mul_self_nonneg b) (by rw [e]; exact hD)]
  unfold FS.mud_234_x_v1
  rw [e, sqrt_mul_self ha, sqrt_mul_self hb]

theorem dlo234 (a b c x1 x5 x6 : ℝ) :
    Flyspeck.delta_234_x 4 4 4 x1 (a * a) (b * b) (c * c) x5 x6 = earD 2 a b c := by
  rw [Flyspeck.Derive.delta_234_eq]
  unfold FS.delta_234_x earD FS.delta_x; ring

theorem dlo126 (a b c x3 x4 x5 : ℝ) :
    Flyspeck.delta_126_x 4 4 4 (a * a) (b * b) x3 x4 x5 (c * c) = earD 2 a b c := by
  rw [Flyspeck.Derive.delta_126_eq]
  unfold FS.delta_126_x earD FS.delta_x; ring

theorem dlo135 (a b c x2 x4 x6 : ℝ) :
    Flyspeck.delta_135_x 4 4 4 (a * a) x2 (b * b) x4 (c * c) x6 = earD 2 a b c := by
  rw [Flyspeck.Derive.delta_135_eq]
  unfold FS.delta_135_x earD FS.delta_x; ring

theorem dhi234 (a b c x1 x5 x6 : ℝ) :
    Flyspeck.delta_234_x ((63 / 25) ^ 2) 4 4 x1 (a * a) (b * b) (c * c) x5 x6 =
      earD (63 / 25) a b c := by
  rw [Flyspeck.Derive.delta_234_eq]
  unfold FS.delta_234_x earD FS.delta_x; ring

theorem dhi126 (a b c x3 x4 x5 : ℝ) :
    Flyspeck.delta_126_x ((63 / 25) ^ 2) 4 4 (a * a) (b * b) x3 x4 x5 (c * c) =
      earD (63 / 25) a b c := by
  rw [Flyspeck.Derive.delta_126_eq]
  unfold FS.delta_126_x earD FS.delta_x; ring

theorem dhi135 (a b c x2 x4 x6 : ℝ) :
    Flyspeck.delta_135_x ((63 / 25) ^ 2) 4 4 (a * a) x2 (b * b) x4 (c * c) x6 =
      earD (63 / 25) a b c := by
  rw [Flyspeck.Derive.delta_135_eq]
  unfold FS.delta_135_x earD FS.delta_x; ring

theorem sqrt_two_two : √((2 : ℝ) * 2) = 2 := sqrt_mul_self (by norm_num)

theorem mudLs234 {a b : ℝ} (c x1 x5 x6 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Flyspeck.mudLs_234_x 4 10 2 2 2 x1 (a * a) (b * b) (c * c) x5 x6 =
      FS.mu_y 2 a b * (1 / 14 * (earD 2 a b c - 16) + 4) := by
  rw [Flyspeck.Derive.mudLs_234_eq (mul_self_nonneg a) (mul_self_nonneg b)]
  unfold FS.mudLs_234_x FS.mu6_x FS.mu_y FS.delta_234_x earD
  rw [sqrt_two_two, sqrt_mul_self ha, sqrt_mul_self hb]
  unfold FS.delta_x; ring

theorem mudLs126 {a b : ℝ} (c x3 x4 x5 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Flyspeck.mudLs_126_x 4 10 2 2 2 (a * a) (b * b) x3 x4 x5 (c * c) =
      FS.mu_y 2 a b * (1 / 14 * (earD 2 a b c - 16) + 4) := by
  rw [Flyspeck.Derive.mudLs_126_eq (mul_self_nonneg a) (mul_self_nonneg b)]
  unfold FS.mudLs_126_x FS.mu6_x FS.mu_y FS.delta_126_x earD
  rw [sqrt_two_two, sqrt_mul_self ha, sqrt_mul_self hb]
  unfold FS.delta_x; ring

theorem mudLs135 {a b : ℝ} (c x2 x4 x6 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Flyspeck.mudLs_135_x 4 10 2 2 2 (a * a) x2 (b * b) x4 (c * c) x6 =
      FS.mu_y 2 a b * (1 / 14 * (earD 2 a b c - 16) + 4) := by
  rw [Flyspeck.Derive.mudLs_135_eq (mul_self_nonneg a) (mul_self_nonneg b)]
  unfold FS.mudLs_135_x FS.mu6_x FS.mu_y FS.delta_135_x earD
  rw [sqrt_two_two, sqrt_mul_self ha, sqrt_mul_self hb]
  unfold FS.delta_x; ring

/-! ### A bound in the form of an inequality `7550003505` -/

theorem hcore0 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {a b c v F Dl Dh : ℝ}
    (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25) (bc : 301 / 100 ≤ c ∧ c ≤ 783 / 200)
    (hF : ∀ w, (2 ≤ w ∧ w ≤ 63 / 25) → earD w a b c = 0 → F = FS.flat_term w)
    (hDl : Dl = earD 2 a b c) (hDh : Dh = earD (63 / 25) a b c) (h : hexOK 0 a b c v) :
    F = v ∧ 0 ≤ Dl ∧ Dh ≤ 0 := by
  obtain ⟨w, bw, h0, rfl⟩ := h
  refine ⟨hF w bw h0, ?_, ?_⟩
  · rw [hDl]
    rcases le_total (earD 2 a b c) 20 with h20 | h20
    · have := ear_mono tm (y := 2) (z := w) ⟨le_rfl, by norm_num⟩ bw.1 ba bb bc h20
      linarith
    · linarith
  · rw [hDh]
    have := ear_mono tm (y := w) (z := 63 / 25) bw bw.2 ba bb bc (by rw [h0]; norm_num)
    linarith

theorem hcore1 {a b c v : ℝ} (h : hexOK 1 a b c v) : (0 : ℝ) = v ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 :=
  ⟨Eq.symm h, le_rfl, le_rfl⟩

theorem hcore2 {a b c v S Dl : ℝ}
    (hS : 0 ≤ earD 2 a b c → S = FS.mu_y 2 a b * √(earD 2 a b c)) (hDl : Dl = earD 2 a b c)
    (h : hexOK 2 a b c v) : S - Flyspeck.sol0 = v ∧ 100 ≤ Dl ∧ (0 : ℝ) ≤ 0 := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨by rw [hS (by linarith), Flyspeck.Derive.sol0_eq], by rw [hDl]; exact h1, le_rfl⟩

theorem hcore3 {a b c v S Dl : ℝ}
    (hS : S = FS.mu_y 2 a b * (1 / 14 * (earD 2 a b c - 16) + 4)) (hDl : Dl = earD 2 a b c)
    (h : hexOK 3 a b c v) : S - Flyspeck.sol0 = v ∧ 16 ≤ Dl ∧ Dl ≤ 100 := by
  obtain ⟨h1, h2, rfl⟩ := h
  exact ⟨by rw [hS, Flyspeck.Derive.sol0_eq], by rw [hDl]; exact h1, by rw [hDl]; exact h2⟩

theorem hcore4 {a b c v Dl : ℝ} (hDl : Dl = earD 2 a b c) (h : hexOK 4 a b c v) :
    0 - Flyspeck.sol0 = v ∧ 0 ≤ Dl ∧ Dl ≤ 16 := by
  obtain ⟨h1, h2, rfl⟩ := h
  exact ⟨by rw [Flyspeck.Derive.sol0_eq]; ring, by rw [hDl]; exact h1, by rw [hDl]; exact h2⟩

end Kepler.Sample
