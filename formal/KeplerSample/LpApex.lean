/-
Sample port, stage 29 of `linear_programming_results`: the angle of a dart with a long edge
(`formal_lp/ineqs/delta_ineq.hl`: `delta_x_pos_apex`, `delta_y_pos_apex`;
`formal_lp/hypermap/ineqs/lp_ineqs_proofs2.vhl`, sections `Ineq71` to `Ineq74`).

* `delta_min1` to `delta_min6`: `delta_x` is a polynomial of degree two in each variable, with
  the leading coefficient not positive, so on an interval it is at least its smaller value at
  the ends;
* `delta_x_pos_apex`, `delta_y_pos_apex`;
* `apex_mono`: the dihedral angle with a shorter opposite edge is at most the angle of the
  dart;
* `ineq71`, `ineq72`, `ineq73`, `ineq74` (the inequalities `181212899 5`, `4`, `3`, `2`).

Flyspeck states `ineq71` and `ineq72` for a face with five darts and uses only that the face
has more than three; `ineq73` and `ineq74` are stated for a face with four darts, which is not
used at all.
-/
import KeplerSample.LpStd3

namespace Kepler.Sample
open Set Function Real

/-! ### `delta_x` on a box -/

theorem delta_min1 {lo hi m x1 x2 x3 x4 x5 x6 : ℝ} (h0 : 0 ≤ x4) (h1 : lo ≤ x1) (h2 : x1 ≤ hi)
    (e1 : m ≤ Flyspeck.delta_x lo x2 x3 x4 x5 x6) (e2 : m ≤ Flyspeck.delta_x hi x2 x3 x4 x5 x6) :
    m ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
  · have hx : x1 = lo := le_antisymm (by rw [he]; exact h2) h1
    rw [hx]
    exact e1
  · have t1 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 e1)
    have t2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e2)
    have t3 := mul_nonneg (mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 h2))
      (sub_nonneg.2 hlt.le)
    have key : (hi - lo) * m ≤ (hi - lo) * Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
      simp only [Flyspeck.delta_x] at t1 t2 ⊢
      linarith
    exact le_of_mul_le_mul_left key (sub_pos.2 hlt)

theorem delta_min2 {lo hi m x1 x2 x3 x4 x5 x6 : ℝ} (h0 : 0 ≤ x5) (h1 : lo ≤ x2) (h2 : x2 ≤ hi)
    (e1 : m ≤ Flyspeck.delta_x x1 lo x3 x4 x5 x6) (e2 : m ≤ Flyspeck.delta_x x1 hi x3 x4 x5 x6) :
    m ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
  · have hx : x2 = lo := le_antisymm (by rw [he]; exact h2) h1
    rw [hx]
    exact e1
  · have t1 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 e1)
    have t2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e2)
    have t3 := mul_nonneg (mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 h2))
      (sub_nonneg.2 hlt.le)
    have key : (hi - lo) * m ≤ (hi - lo) * Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
      simp only [Flyspeck.delta_x] at t1 t2 ⊢
      linarith
    exact le_of_mul_le_mul_left key (sub_pos.2 hlt)

theorem delta_min3 {lo hi m x1 x2 x3 x4 x5 x6 : ℝ} (h0 : 0 ≤ x6) (h1 : lo ≤ x3) (h2 : x3 ≤ hi)
    (e1 : m ≤ Flyspeck.delta_x x1 x2 lo x4 x5 x6) (e2 : m ≤ Flyspeck.delta_x x1 x2 hi x4 x5 x6) :
    m ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
  · have hx : x3 = lo := le_antisymm (by rw [he]; exact h2) h1
    rw [hx]
    exact e1
  · have t1 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 e1)
    have t2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e2)
    have t3 := mul_nonneg (mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 h2))
      (sub_nonneg.2 hlt.le)
    have key : (hi - lo) * m ≤ (hi - lo) * Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
      simp only [Flyspeck.delta_x] at t1 t2 ⊢
      linarith
    exact le_of_mul_le_mul_left key (sub_pos.2 hlt)

theorem delta_min4 {lo hi m x1 x2 x3 x4 x5 x6 : ℝ} (h0 : 0 ≤ x1) (h1 : lo ≤ x4) (h2 : x4 ≤ hi)
    (e1 : m ≤ Flyspeck.delta_x x1 x2 x3 lo x5 x6) (e2 : m ≤ Flyspeck.delta_x x1 x2 x3 hi x5 x6) :
    m ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
  · have hx : x4 = lo := le_antisymm (by rw [he]; exact h2) h1
    rw [hx]
    exact e1
  · have t1 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 e1)
    have t2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e2)
    have t3 := mul_nonneg (mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 h2))
      (sub_nonneg.2 hlt.le)
    have key : (hi - lo) * m ≤ (hi - lo) * Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
      simp only [Flyspeck.delta_x] at t1 t2 ⊢
      linarith
    exact le_of_mul_le_mul_left key (sub_pos.2 hlt)

theorem delta_min5 {lo hi m x1 x2 x3 x4 x5 x6 : ℝ} (h0 : 0 ≤ x2) (h1 : lo ≤ x5) (h2 : x5 ≤ hi)
    (e1 : m ≤ Flyspeck.delta_x x1 x2 x3 x4 lo x6) (e2 : m ≤ Flyspeck.delta_x x1 x2 x3 x4 hi x6) :
    m ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
  · have hx : x5 = lo := le_antisymm (by rw [he]; exact h2) h1
    rw [hx]
    exact e1
  · have t1 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 e1)
    have t2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e2)
    have t3 := mul_nonneg (mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 h2))
      (sub_nonneg.2 hlt.le)
    have key : (hi - lo) * m ≤ (hi - lo) * Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
      simp only [Flyspeck.delta_x] at t1 t2 ⊢
      linarith
    exact le_of_mul_le_mul_left key (sub_pos.2 hlt)

theorem delta_min6 {lo hi m x1 x2 x3 x4 x5 x6 : ℝ} (h0 : 0 ≤ x3) (h1 : lo ≤ x6) (h2 : x6 ≤ hi)
    (e1 : m ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 lo) (e2 : m ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 hi) :
    m ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
  · have hx : x6 = lo := le_antisymm (by rw [he]; exact h2) h1
    rw [hx]
    exact e1
  · have t1 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 e1)
    have t2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e2)
    have t3 := mul_nonneg (mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 h2))
      (sub_nonneg.2 hlt.le)
    have key : (hi - lo) * m ≤ (hi - lo) * Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
      simp only [Flyspeck.delta_x] at t1 t2 ⊢
      linarith
    exact le_of_mul_le_mul_left key (sub_pos.2 hlt)

theorem apex_box6 {x1 x2 x3 x4 x5 x6 : ℝ} (v1 : x1 = 4 ∨ x1 = 3969 / 625)
    (v2 : x2 = 4 ∨ x2 = 3969 / 625) (v3 : x3 = 4 ∨ x3 = 3969 / 625)
    (v4 : x4 = 4 ∨ x4 = 9) (v5 : x5 = 4 ∨ x5 = 9) (h6 : 4 ≤ x6 ∧ x6 ≤ 9) :
    1 ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
  rcases v1 with rfl | rfl <;> rcases v2 with rfl | rfl <;> rcases v3 with rfl | rfl <;>
    rcases v4 with rfl | rfl <;> rcases v5 with rfl | rfl <;>
    refine delta_min6 (by norm_num) h6.1 h6.2 ?_ ?_ <;>
    (unfold Flyspeck.delta_x; norm_num)

theorem apex_box5 {x1 x2 x3 x4 x5 x6 : ℝ} (v1 : x1 = 4 ∨ x1 = 3969 / 625)
    (v2 : x2 = 4 ∨ x2 = 3969 / 625) (v3 : x3 = 4 ∨ x3 = 3969 / 625)
    (v4 : x4 = 4 ∨ x4 = 9) (h5 : 4 ≤ x5 ∧ x5 ≤ 9) (h6 : 4 ≤ x6 ∧ x6 ≤ 9) :
    1 ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
  exact delta_min5 (by rcases v2 with rfl | rfl <;> norm_num) h5.1 h5.2 (apex_box6 v1 v2 v3 v4 (Or.inl rfl) h6)
    (apex_box6 v1 v2 v3 v4 (Or.inr rfl) h6)

theorem apex_box4 {x1 x2 x3 x4 x5 x6 : ℝ} (v1 : x1 = 4 ∨ x1 = 3969 / 625)
    (v2 : x2 = 4 ∨ x2 = 3969 / 625) (v3 : x3 = 4 ∨ x3 = 3969 / 625)
    (h4 : 4 ≤ x4 ∧ x4 ≤ 9) (h5 : 4 ≤ x5 ∧ x5 ≤ 9) (h6 : 4 ≤ x6 ∧ x6 ≤ 9) :
    1 ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
  exact delta_min4 (by rcases v1 with rfl | rfl <;> norm_num) h4.1 h4.2 (apex_box5 v1 v2 v3 (Or.inl rfl) h5 h6)
    (apex_box5 v1 v2 v3 (Or.inr rfl) h5 h6)

theorem apex_box3 {x1 x2 x3 x4 x5 x6 : ℝ} (v1 : x1 = 4 ∨ x1 = 3969 / 625)
    (v2 : x2 = 4 ∨ x2 = 3969 / 625) (h3 : 4 ≤ x3 ∧ x3 ≤ 3969 / 625)
    (h4 : 4 ≤ x4 ∧ x4 ≤ 9) (h5 : 4 ≤ x5 ∧ x5 ≤ 9) (h6 : 4 ≤ x6 ∧ x6 ≤ 9) :
    1 ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
  exact delta_min3 (by linarith [h6.1]) h3.1 h3.2 (apex_box4 v1 v2 (Or.inl rfl) h4 h5 h6)
    (apex_box4 v1 v2 (Or.inr rfl) h4 h5 h6)

theorem apex_box2 {x1 x2 x3 x4 x5 x6 : ℝ} (v1 : x1 = 4 ∨ x1 = 3969 / 625)
    (h2 : 4 ≤ x2 ∧ x2 ≤ 3969 / 625) (h3 : 4 ≤ x3 ∧ x3 ≤ 3969 / 625)
    (h4 : 4 ≤ x4 ∧ x4 ≤ 9) (h5 : 4 ≤ x5 ∧ x5 ≤ 9) (h6 : 4 ≤ x6 ∧ x6 ≤ 9) :
    1 ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
  exact delta_min2 (by linarith [h5.1]) h2.1 h2.2 (apex_box3 v1 (Or.inl rfl) h3 h4 h5 h6)
    (apex_box3 v1 (Or.inr rfl) h3 h4 h5 h6)

theorem apex_box1 {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 4 ≤ x1 ∧ x1 ≤ 3969 / 625)
    (h2 : 4 ≤ x2 ∧ x2 ≤ 3969 / 625) (h3 : 4 ≤ x3 ∧ x3 ≤ 3969 / 625)
    (h4 : 4 ≤ x4 ∧ x4 ≤ 9) (h5 : 4 ≤ x5 ∧ x5 ≤ 9) (h6 : 4 ≤ x6 ∧ x6 ≤ 9) :
    1 ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by
  exact delta_min1 (by linarith [h4.1]) h1.1 h1.2 (apex_box2 (Or.inl rfl) h2 h3 h4 h5 h6)
    (apex_box2 (Or.inr rfl) h2 h3 h4 h5 h6)

/-- `delta_x_pos_apex`. -/
theorem delta_x_pos_apex {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 4 ≤ x1 ∧ x1 ≤ 3969 / 625)
    (h2 : 4 ≤ x2 ∧ x2 ≤ 3969 / 625) (h3 : 4 ≤ x3 ∧ x3 ≤ 3969 / 625)
    (h4 : 4 ≤ x4 ∧ x4 ≤ 9) (h5 : 4 ≤ x5 ∧ x5 ≤ 9) (h6 : 4 ≤ x6 ∧ x6 ≤ 9) :
    1 ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6 :=
  apex_box1 h1 h2 h3 h4 h5 h6

theorem sq_box {a hi : ℝ} (h : 2 ≤ a ∧ a ≤ hi) : 4 ≤ a * a ∧ a * a ≤ hi * hi :=
  ⟨by nlinarith [h.1], mul_self_le_mul_self (by linarith [h.1]) h.2⟩

/-- `delta_y_pos_apex`. -/
theorem delta_y_pos_apex {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25)
    (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 3) (h5 : 2 ≤ y5 ∧ y5 ≤ 3) (h6 : 2 ≤ y6 ∧ y6 ≤ 3) :
    0 ≤ Flyspeck.delta_y y1 y2 y3 y4 y5 y6 := by
  have e : (63 : ℝ) / 25 * (63 / 25) = 3969 / 625 := by norm_num
  have e' : (3 : ℝ) * 3 = 9 := by norm_num
  have q1 := sq_box h1
  have q2 := sq_box h2
  have q3 := sq_box h3
  have q4 := sq_box h4
  have q5 := sq_box h5
  have q6 := sq_box h6
  rw [e] at q1 q2 q3
  rw [e'] at q4 q5 q6
  have := delta_x_pos_apex q1 q2 q3 q4 q5 q6
  unfold Flyspeck.delta_y
  linarith

/-! ### The angle of a dart -/

variable {V : Set Space} {E : Set (Set Space)} {d : Space × Space}

/-- The dihedral angle with a shorter opposite edge is at most the angle of the dart. -/
theorem apex_mono (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) {a : ℝ} (ha : 2 ≤ a ∧ a ≤ 3)
    (hle : a ≤ y4'Fan V E d) (b5 : y5Fan V E d ≤ 3) (b6 : y6Fan d ≤ 3) :
    Flyspeck.dih_y (y1Fan d) (y2Fan d) (y3Fan V E d) a (y5Fan V E d) (y6Fan d) ≤
      azimDart V E d := by
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  have hd1 : d ∈ dart1OfFan E := by
    obtain ⟨v, w⟩ := d
    exact (dart_edge h.1 h.2.1 hd).1
  rw [azim_fan_eq_dih_y h hd]
  exact dih_y_mono_le4 (by linarith [ha.1]) hle (fan_ups_x_pos h.1 hd1).1
    (fan_ups_x_pos h.1 hd1).2
    (delta_y_pos_apex ⟨y1_lo h hd, (y1_hi h hd).trans k⟩ ⟨y2_lo h hd, (y2_hi h hd).trans k⟩
      ⟨y3_lo h hd, (y3_hi h hd).trans k⟩ ha ⟨y5_lo h hd, b5⟩ ⟨y6_lo h hd, b6⟩)
    (fan_delta_y_pos h.1 hd1)

theorem apex_bounds3 (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) :
    (2 ≤ y1Fan d ∧ y1Fan d ≤ 63 / 25) ∧ (2 ≤ y2Fan d ∧ y2Fan d ≤ 63 / 25) ∧
      (2 ≤ y3Fan V E d ∧ y3Fan V E d ≤ 63 / 25) := by
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  exact ⟨⟨y1_lo h hd, (y1_hi h hd).trans k⟩, ⟨y2_lo h hd, (y2_hi h hd).trans k⟩,
    ⟨y3_lo h hd, (y3_hi h hd).trans k⟩⟩

/-- `ineq71`. -/
theorem ineq71 (i : Flyspeck.r_181212899_5) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face d).ncard)
    (b5 : 252 / 100 ≤ y5Fan V E d ∧ y5Fan V E d ≤ Flyspeck.sqrt8) (b6 : y6Fan d ≤ 252 / 100) :
    azimDart V E d - 1448 / 1000 - 266 / 1000 * (y1Fan d - 2) +
      295 / 1000 * (y3Fan V E d - 2) + 57 / 100 * (y2Fan d - 2) -
      745 / 1000 * (252 / 100 - 252 / 100) + 268 / 1000 * (y6Fan d - 2) +
      385 / 1000 * (y5Fan V E d - 252 / 100) ≥ 0 := by
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  have k' : (63 : ℝ) / 25 ≤ 252 / 100 := by norm_num
  obtain ⟨c1, c2, c3⟩ := apex_bounds3 h hd
  have key := i (y1Fan d) (y2Fan d) (y3Fan V E d) (63 / 25) (y5Fan V E d) (y6Fan d)
  simp only [Flyspeck.ineq, Flyspeck.apexff5] at key
  have q := key c1 c2 c3 ⟨le_refl _, le_refl _⟩ ⟨k'.trans b5.1, b5.2⟩ ⟨y6_lo h hd, b6.trans k⟩
  have mono := apex_mono h hd (a := 63 / 25) ⟨by norm_num, by norm_num⟩ ((by norm_num : (63 : ℝ) / 25 ≤ 252 / 100).trans (y4'_lo_2h0 h hd hk))
    (b5.2.trans sqrt8_le_three) (b6.trans (by norm_num))
  linarith

/-- `ineq72`. -/
theorem ineq72 (i : Flyspeck.r_181212899_4) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face d).ncard)
    (b6 : 252 / 100 ≤ y6Fan d ∧ y6Fan d ≤ Flyspeck.sqrt8) (b5 : y5Fan V E d ≤ 252 / 100) :
    azimDart V E d - 1448 / 1000 - 266 / 1000 * (y1Fan d - 2) +
      295 / 1000 * (y2Fan d - 2) + 57 / 100 * (y3Fan V E d - 2) -
      745 / 1000 * (252 / 100 - 252 / 100) + 268 / 1000 * (y5Fan V E d - 2) +
      385 / 1000 * (y6Fan d - 252 / 100) ≥ 0 := by
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  have k' : (63 : ℝ) / 25 ≤ 252 / 100 := by norm_num
  obtain ⟨c1, c2, c3⟩ := apex_bounds3 h hd
  have key := i (y1Fan d) (y2Fan d) (y3Fan V E d) (63 / 25) (y5Fan V E d) (y6Fan d)
  simp only [Flyspeck.ineq, Flyspeck.apexf5] at key
  have q := key c1 c2 c3 ⟨le_refl _, le_refl _⟩ ⟨y5_lo h hd, b5.trans k⟩ ⟨k'.trans b6.1, b6.2⟩
  have mono := apex_mono h hd (a := 63 / 25) ⟨by norm_num, by norm_num⟩ ((by norm_num : (63 : ℝ) / 25 ≤ 252 / 100).trans (y4'_lo_2h0 h hd hk))
    (b5.trans (by norm_num)) (b6.2.trans sqrt8_le_three)
  linarith

/-- `ineq73`. -/
theorem ineq73 (i : Flyspeck.r_181212899_3) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (b4 : Flyspeck.sqrt8 ≤ y4'Fan V E d)
    (b5 : 252 / 100 ≤ y5Fan V E d ∧ y5Fan V E d ≤ Flyspeck.sqrt8) (b6 : y6Fan d ≤ 252 / 100) :
    azimDart V E d - 1448 / 1000 - 266 / 1000 * (y1Fan d - 2) +
      295 / 1000 * (y3Fan V E d - 2) + 57 / 100 * (y2Fan d - 2) -
      745 / 1000 * (Flyspeck.sqrt8 - 252 / 100) + 268 / 1000 * (y6Fan d - 2) +
      385 / 1000 * (y5Fan V E d - 252 / 100) ≥ 0 := by
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  have k' : (63 : ℝ) / 25 ≤ 252 / 100 := by norm_num
  obtain ⟨c1, c2, c3⟩ := apex_bounds3 h hd
  have key := i (y1Fan d) (y2Fan d) (y3Fan V E d) (Flyspeck.sqrt8) (y5Fan V E d) (y6Fan d)
  simp only [Flyspeck.ineq, Flyspeck.apexff4] at key
  have q := key c1 c2 c3 ⟨le_refl _, le_refl _⟩ ⟨k'.trans b5.1, b5.2⟩ ⟨y6_lo h hd, b6.trans k⟩
  have mono := apex_mono h hd (a := Flyspeck.sqrt8) ⟨by linarith [sqrt8_lo], sqrt8_le_three⟩ b4
    (b5.2.trans sqrt8_le_three) (b6.trans (by norm_num))
  linarith

/-- `ineq74`. -/
theorem ineq74 (i : Flyspeck.r_181212899_2) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (b4 : Flyspeck.sqrt8 ≤ y4'Fan V E d)
    (b6 : 252 / 100 ≤ y6Fan d ∧ y6Fan d ≤ Flyspeck.sqrt8) (b5 : y5Fan V E d ≤ 252 / 100) :
    azimDart V E d - 1448 / 1000 - 266 / 1000 * (y1Fan d - 2) +
      295 / 1000 * (y2Fan d - 2) + 57 / 100 * (y3Fan V E d - 2) -
      745 / 1000 * (Flyspeck.sqrt8 - 252 / 100) + 268 / 1000 * (y5Fan V E d - 2) +
      385 / 1000 * (y6Fan d - 252 / 100) ≥ 0 := by
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  have k' : (63 : ℝ) / 25 ≤ 252 / 100 := by norm_num
  obtain ⟨c1, c2, c3⟩ := apex_bounds3 h hd
  have key := i (y1Fan d) (y2Fan d) (y3Fan V E d) (Flyspeck.sqrt8) (y5Fan V E d) (y6Fan d)
  simp only [Flyspeck.ineq, Flyspeck.apexf4] at key
  have q := key c1 c2 c3 ⟨le_refl _, le_refl _⟩ ⟨y5_lo h hd, b5.trans k⟩ ⟨k'.trans b6.1, b6.2⟩
  have mono := apex_mono h hd (a := Flyspeck.sqrt8) ⟨by linarith [sqrt8_lo], sqrt8_le_three⟩ b4
    (b5.trans (by norm_num)) (b6.2.trans sqrt8_le_three)
  linarith

end Kepler.Sample
