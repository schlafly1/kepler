/-
Sample port: a sequence with the closed conditions `PolyCond` gives a fan (the first part of
`CLOSED_SY`, `local/WJSCPRO.hl`).

`polyCond_fan : 3 < k → PolyCond k vv → FAN 0 (Scs.nodes vv) (Scs.edges vv)`.

The cones on two edges or nodes meet in the cone on what they share (`fan7`):

* `poly_ray`: two nodes on one ray are equal;
* `no_cone` (from `four_point`): no node is in the open cone on an edge;
* `open_open`: two edges whose open cones meet are equal.  All nodes are on the nonnegative
  side of both edges, so the four ends are in one plane; there, in the coordinates of one edge
  (`planar_core`), each end of the one edge is in the closed cone on the other, hence is an end
  of the other.

Not Flyspeck's proof, which takes limits of sequences of fans.
-/
import KeplerSample.PolyCond

namespace Kepler.Sample
open Set Function Real

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-! ### Two points of the annulus -/

/-- Two points of the annulus at distance between `2` and `3.01` span a plane with the
origin. -/
theorem cross_pos {a b : Space} (ha : a ∈ ballAnnulus) (hb : b ∈ ballAnnulus)
    (h1 : 2 ≤ dist a b) (h2 : dist a b ≤ 3.01) : 0 < triple a b (cross a b) := by
  have e : triple a b (cross a b) = inner ℝ a a * inner ℝ b b - inner ℝ a b ^ 2 := by tr
  obtain ⟨a1, a2⟩ := annulus_norm ha
  obtain ⟨b1, b2⟩ := annulus_norm hb
  have hd : dist a b ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a b + ‖b‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
  rw [e, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  obtain ⟨X, hX⟩ : ∃ X, X = ‖a‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ‖b‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = inner ℝ a b := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = dist a b := ⟨_, rfl⟩
  rw [← hX, ← hY, ← hP, ← hD] at hd
  rw [← hD] at h1 h2
  rw [← hX, ← hY, ← hP]
  have X1 : 4 ≤ X := by rw [hX]; nlinarith
  have X2 : X ≤ 6.3504 := by rw [hX]; nlinarith
  have Y1 : 4 ≤ Y := by rw [hY]; nlinarith
  have Y2 : Y ≤ 6.3504 := by rw [hY]; nlinarith
  have D1 : 4 ≤ D ^ 2 := by nlinarith
  have D2 : D ^ 2 ≤ 9.0601 := by nlinarith
  by_cases hP0 : 0 ≤ P
  · have hQ : P ≤ (X + Y - 4) / 2 := by linarith
    have hPQ : P ^ 2 ≤ ((X + Y - 4) / 2) ^ 2 := pow_le_pow_left₀ hP0 hQ 2
    have g : 4 * X * Y - (X + Y - 4) ^ 2 - 9.6496 * Y =
        Y * (6.3504 - Y) + (X - 4) * (2 * Y - X + 4) := by ring
    have g1 : 0 ≤ Y * (6.3504 - Y) := mul_nonneg (by linarith) (by linarith)
    have g2 : 0 ≤ (X - 4) * (2 * Y - X + 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hP1 : P < 0 := not_le.1 hP0
    have hP2 : -0.54 ≤ P := by linarith
    have : P ^ 2 ≤ 0.54 ^ 2 := by nlinarith
    nlinarith

/-- Two points of the annulus on one ray, at distance at least `2` if they differ, are equal. -/
theorem ray_eq {u w : Space} (hu : u ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (hd : u ≠ w → 2 ≤ dist u w) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p • u = q • w) :
    u = w := by
  by_contra hne
  have hd := hd hne
  obtain ⟨u1, u2⟩ := annulus_norm hu
  obtain ⟨w1, w2⟩ := annulus_norm hw
  have e1 : q • (u - w) = (q - p) • u := by
    rw [smul_sub, ← h]
    module
  have n1 : q * dist u w = |q - p| * ‖u‖ := by
    have := congrArg norm e1
    rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq,
      ← dist_eq_norm] at this
  have n2 : p * ‖u‖ = q * ‖w‖ := by
    have := congrArg norm h
    rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp,
      abs_of_pos hq] at this
  have n3 : |q - p| * ‖u‖ = |q * ‖u‖ - q * ‖w‖| := by
    rw [← n2, ← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg u)]
  have n4 : |q * ‖u‖ - q * ‖w‖| ≤ q * 0.52 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  nlinarith

/-! ### The plane of an edge -/

/-- In the coordinates of `a`, `b`: if the open cones on `{a, b}` and `{c, d}` meet, no end is
in the open cone on the other pair, and `c` has a positive first coordinate, then `a` is on the
ray of `c` and `b` on the ray of `d`. -/
theorem planar_aux {a b c d n : Space} (hT : triple a b n ≠ 0) {c1 c2 d1 d2 α β γ δ : ℝ}
    (hc : c = c1 • a + c2 • b) (hd : d = d1 • a + d2 • b) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hδ : 0 < δ) (hx : α • a + β • b = γ • c + δ • d)
    (hC : ∀ z, z = c ∨ z = d → ∀ r p q : ℝ, 0 < r → 0 < p → 0 < q →
      r • z = p • a + q • b → False)
    (hA : ∀ z, z = a ∨ z = b → ∀ r p q : ℝ, 0 < r → 0 < p → 0 < q →
      r • z = p • c + q • d → False)
    (hR : ∀ u w, u = a ∨ u = b → w = c ∨ w = d → ∀ p q : ℝ, 0 < p → 0 < q →
      p • u = q • w → u = w)
    (hc1 : 0 < c1) : a = c ∧ b = d := by
  have h0 : (α - (γ * c1 + δ * d1)) • a + (β - (γ * c2 + δ * d2)) • b = 0 := by
    have : (α - (γ * c1 + δ * d1)) • a + (β - (γ * c2 + δ * d2)) • b =
        (α • a + β • b) - (γ • (c1 • a + c2 • b) + δ • (d1 • a + d2 • b)) := by module
    rw [this, hx, hc, hd, sub_self]
  obtain ⟨eα, eβ⟩ := indep_of_triple hT h0
  have hc2 : c2 ≤ 0 := by
    by_contra h
    exact hC c (Or.inl rfl) 1 c1 c2 one_pos hc1 (not_le.1 h) (by rw [one_smul]; exact hc)
  have hd2 : 0 < d2 := by
    by_contra h
    have h' : d2 ≤ 0 := not_lt.1 h
    nlinarith [mul_nonneg hγ.le (neg_nonneg.2 hc2), mul_nonneg hδ.le (neg_nonneg.2 h')]
  have hd1 : d1 ≤ 0 := by
    by_contra h
    exact hC d (Or.inr rfl) 1 d1 d2 one_pos (not_le.1 h) hd2 (by rw [one_smul]; exact hd)
  have key : γ * δ * (c1 * d2 - c2 * d1) = α * β - α * γ * c2 - δ * d1 * β := by
    have e1 : α = γ * c1 + δ * d1 := by linarith
    have e2 : β = γ * c2 + δ * d2 := by linarith
    rw [e1, e2]
    ring
  have hD : 0 < c1 * d2 - c2 * d1 := by
    by_contra h
    have h' : c1 * d2 - c2 * d1 ≤ 0 := not_lt.1 h
    have t1 : 0 < α * β := mul_pos hα hβ
    have t2 : 0 ≤ α * γ * (-c2) := mul_nonneg (mul_pos hα hγ).le (neg_nonneg.2 hc2)
    have t3 : 0 ≤ δ * (-d1) * β := mul_nonneg (mul_nonneg hδ.le (neg_nonneg.2 hd1)) hβ.le
    have t4 : γ * δ * (c1 * d2 - c2 * d1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hγ hδ).le h'
    nlinarith
  have ea : (c1 * d2 - c2 * d1) • a = d2 • c + (-c2) • d := by
    rw [hc, hd]
    module
  have eb : (c1 * d2 - c2 * d1) • b = (-d1) • c + c1 • d := by
    rw [hc, hd]
    module
  constructor
  · by_cases h : c2 = 0
    · have ea' : (c1 * d2 - c2 * d1) • a = d2 • c := by
        rw [ea, h, neg_zero, zero_smul, add_zero]
      exact hR a c (Or.inl rfl) (Or.inl rfl) _ _ hD hd2 ea'
    · exact (hA a (Or.inl rfl) _ _ _ hD hd2
        (neg_pos.2 (lt_of_le_of_ne hc2 h)) ea).elim
  · by_cases h : d1 = 0
    · have eb' : (c1 * d2 - c2 * d1) • b = c1 • d := by
        rw [eb, h, neg_zero, zero_smul, zero_add]
      exact hR b d (Or.inr rfl) (Or.inr rfl) _ _ hD hc1 eb'
    · exact (hA b (Or.inr rfl) _ _ _ hD
        (neg_pos.2 (lt_of_le_of_ne hd1 h)) hc1 eb).elim

theorem planar_core {a b c d n : Space} (hT : triple a b n ≠ 0) {c1 c2 d1 d2 α β γ δ : ℝ}
    (hc : c = c1 • a + c2 • b) (hd : d = d1 • a + d2 • b) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hδ : 0 < δ) (hx : α • a + β • b = γ • c + δ • d)
    (hC : ∀ z, z = c ∨ z = d → ∀ r p q : ℝ, 0 < r → 0 < p → 0 < q →
      r • z = p • a + q • b → False)
    (hA : ∀ z, z = a ∨ z = b → ∀ r p q : ℝ, 0 < r → 0 < p → 0 < q →
      r • z = p • c + q • d → False)
    (hR : ∀ u w, u = a ∨ u = b → w = c ∨ w = d → ∀ p q : ℝ, 0 < p → 0 < q →
      p • u = q • w → u = w) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hc1 : 0 < c1
  · exact Or.inl (planar_aux hT hc hd hα hβ hγ hδ hx hC hA hR hc1)
  · right
    have h0 : (α - (γ * c1 + δ * d1)) • a + (β - (γ * c2 + δ * d2)) • b = 0 := by
      have : (α - (γ * c1 + δ * d1)) • a + (β - (γ * c2 + δ * d2)) • b =
          (α • a + β • b) - (γ • (c1 • a + c2 • b) + δ • (d1 • a + d2 • b)) := by module
      rw [this, hx, hc, hd, sub_self]
    obtain ⟨eα, -⟩ := indep_of_triple hT h0
    have hd1 : 0 < d1 := by
      by_contra h
      have h' : d1 ≤ 0 := not_lt.1 h
      nlinarith [mul_nonneg hγ.le (neg_nonneg.2 (not_lt.1 hc1)),
        mul_nonneg hδ.le (neg_nonneg.2 h')]
    exact planar_aux hT hd hc hα hβ hδ hγ (by rw [hx, add_comm])
      (fun z hz => hC z hz.symm)
      (fun z hz r p q hr hp hq e => hA z hz r q p hr hq hp (by rw [e, add_comm]))
      (fun u w hu hw => hR u w hu hw.symm) hd1

/-! ### The nodes of a sequence -/

section poly
variable {vv : ℕ → Space} {k : ℕ}

theorem node_ne_zero (hP : PolyCond k vv) (i : ℕ) : (0 : Space) ≠ vv i := by
  intro h
  have := (annulus_norm (hP.2.1 i)).1
  rw [← h, norm_zero] at this
  linarith

theorem adj_ne (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) : vv i ≠ vv (i + 1) := by
  intro e
  have := hP.2.2.1 i (i + 1) (mod_shift_ne one_pos (by omega))
  rw [e, dist_self] at this
  linarith

theorem edge_triple_pos (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) :
    0 < triple (vv i) (vv (i + 1)) (cross (vv i) (vv (i + 1))) :=
  cross_pos (hP.2.1 i) (hP.2.1 (i + 1))
    (hP.2.2.1 i (i + 1) (mod_shift_ne one_pos (by omega))) (hP.2.2.2.1 i)

/-- Two nodes on one ray are equal. -/
theorem poly_ray (hP : PolyCond k vv) (m l : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : p • vv m = q • vv l) : vv m = vv l :=
  ray_eq (hP.2.1 m) (hP.2.1 l)
    (fun hne => hP.2.2.1 m l fun e => hne (seq_same hP.1 e)) hp hq h

/-- No node is in the open cone on an edge. -/
theorem no_cone (hk : 3 < k) (hP : PolyCond k vv) (i m : ℕ) {r p q : ℝ} (hr : 0 < r)
    (hp : 0 < p) (hq : 0 < q) (h : r • vv m = p • vv i + q • vv (i + 1)) : False := by
  have hT := (edge_triple_pos hk hP i).ne'
  by_cases h1 : m % k = i % k
  · rw [seq_same hP.1 h1] at h
    have h0 : (p - r) • vv i + q • vv (i + 1) = 0 := by
      have : (p - r) • vv i + q • vv (i + 1) = (p • vv i + q • vv (i + 1)) - r • vv i := by
        module
      rw [this, ← h, sub_self]
    exact hq.ne' (indep_of_triple hT h0).2
  by_cases h2 : m % k = (i + 1) % k
  · rw [seq_same hP.1 h2] at h
    have h0 : p • vv i + (q - r) • vv (i + 1) = 0 := by
      have : p • vv i + (q - r) • vv (i + 1) =
          (p • vv i + q • vv (i + 1)) - r • vv (i + 1) := by module
      rw [this, ← h, sub_self]
    exact hp.ne' (indep_of_triple hT h0).1
  have e : vv m = (p / r) • vv i + (q / r) • vv (i + 1) := by
    calc vv m = (1 / r) • (r • vv m) := by
          rw [smul_smul, one_div_mul_cancel hr.ne', one_smul]
      _ = _ := by
          rw [h, smul_add, smul_smul, smul_smul, one_div_mul_eq_div, one_div_mul_eq_div]
  exact four_point (hP.2.1 i) (hP.2.1 (i + 1)) (hP.2.1 m) (hP.2.2.1 m i h1)
    (hP.2.2.1 m (i + 1) h2) (hP.2.2.2.1 i) (div_pos hp hr) (div_pos hq hr) e

/-- Two edges whose open cones meet are equal. -/
theorem open_open (hk : 3 < k) (hP : PolyCond k vv) (i j : ℕ) {α β γ δ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hx : α • vv i + β • vv (i + 1) = γ • vv j + δ • vv (j + 1)) :
    (vv i = vv j ∧ vv (i + 1) = vv (j + 1)) ∨ (vv i = vv (j + 1) ∧ vv (i + 1) = vv j) := by
  have hT := (edge_triple_pos hk hP i).ne'
  have z1 : triple (vv i) (vv (i + 1)) (vv i) = 0 := by tr
  have z2 : triple (vv i) (vv (i + 1)) (vv (i + 1)) = 0 := by tr
  have s1 : triple (vv i) (vv (i + 1)) (α • vv i + β • vv (i + 1)) = 0 := by
    rw [triple_combo, z1, z2, mul_zero, mul_zero, add_zero]
  rw [hx, triple_combo] at s1
  have tc := hP.2.2.2.2 i j
  have td := hP.2.2.2.2 i (j + 1)
  have tc0 : triple (vv i) (vv (i + 1)) (vv j) = 0 := by
    nlinarith [mul_nonneg hγ.le tc, mul_nonneg hδ.le td]
  have td0 : triple (vv i) (vv (i + 1)) (vv (j + 1)) = 0 := by
    nlinarith [mul_nonneg hγ.le tc, mul_nonneg hδ.le td]
  have hc := tri_expand' hT (vv j)
  have hd := tri_expand' hT (vv (j + 1))
  rw [tc0, zero_div, zero_smul, add_zero] at hc
  rw [td0, zero_div, zero_smul, add_zero] at hd
  refine planar_core hT hc hd hα hβ hγ hδ hx ?_ ?_ ?_
  · rintro z (rfl | rfl) r p q hr hp hq e
    · exact no_cone hk hP i j hr hp hq e
    · exact no_cone hk hP i (j + 1) hr hp hq e
  · rintro z (rfl | rfl) r p q hr hp hq e
    · exact no_cone hk hP j i hr hp hq e
    · exact no_cone hk hP j (i + 1) hr hp hq e
  · rintro u w (rfl | rfl) (rfl | rfl) p q hp hq e
    · exact poly_ray hP _ _ hp hq e
    · exact poly_ray hP _ _ hp hq e
    · exact poly_ray hP _ _ hp hq e
    · exact poly_ray hP _ _ hp hq e

end poly

/-! ### Cones on a node, on a pair, on a subset of a pair -/

theorem cone_single_iff {a p : Space} (h0a : (0 : Space) ≠ a) :
    p ∈ affGe {0} {a} ↔ ∃ α : ℝ, 0 ≤ α ∧ p = α • a := by
  classical
  constructor
  · intro hp
    obtain ⟨s1, s2, h2, -, rfl⟩ := mem_affGe_1_1 h0a hp
    exact ⟨s2, h2, by rw [smul_zero, zero_add]⟩
  · rintro ⟨α, hα, rfl⟩
    refine ⟨fun y => if y = a then α else 1 - α, ?_, ?_, ?_⟩
    · rw [singleton_union, finsum_mem_pair h0a]
      simp [h0a]
    · intro w hw
      rw [mem_singleton_iff.1 hw]
      simpa using hα
    · rw [singleton_union, finsum_mem_pair h0a]
      simp [h0a]

theorem cone_iff {a b p : Space} (h0a : (0 : Space) ≠ a) (h0b : (0 : Space) ≠ b) :
    p ∈ affGe {0} {a, b} ↔ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ p = α • a + β • b := by
  by_cases hab : a = b
  · subst hab
    rw [pair_eq_singleton, cone_single_iff h0a]
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact ⟨α, 0, hα, le_rfl, by simp⟩
    · rintro ⟨α, β, hα, hβ, rfl⟩
      exact ⟨α + β, add_nonneg hα hβ, (add_smul _ _ _).symm⟩
  · exact affGe_pair_iff h0a h0b hab

theorem sub_affGe {S : Set Space} {a b p : Space} (hS : S ⊆ {a, b}) (h0a : (0 : Space) ≠ a)
    (h0b : (0 : Space) ≠ b) (hp : p ∈ affGe {0} S) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ p = α • a + β • b := by
  rcases subset_pair_iff_eq.1 hS with rfl | rfl | rfl | rfl
  · rw [affGe_empty] at hp
    exact ⟨0, 0, le_rfl, le_rfl, by rw [mem_singleton_iff.1 hp]; simp⟩
  · obtain ⟨α, hα, rfl⟩ := (cone_single_iff h0a).1 hp
    exact ⟨α, 0, hα, le_rfl, by simp⟩
  · obtain ⟨β, hβ, rfl⟩ := (cone_single_iff h0b).1 hp
    exact ⟨0, β, le_rfl, hβ, by simp⟩
  · exact (cone_iff h0a h0b).1 hp

theorem ray_affGe {S : Set Space} {a b u : Space} (hS : S ⊆ {a, b}) (h0a : (0 : Space) ≠ a)
    (h0b : (0 : Space) ≠ b) (hu : u ∈ S) {l : ℝ} (hl : 0 ≤ l) : l • u ∈ affGe {0} S := by
  rcases subset_pair_iff_eq.1 hS with rfl | rfl | rfl | rfl
  · exact absurd hu (notMem_empty _)
  · rw [mem_singleton_iff.1 hu]
    exact (cone_single_iff h0a).2 ⟨l, hl, rfl⟩
  · rw [mem_singleton_iff.1 hu]
    exact (cone_single_iff h0b).2 ⟨l, hl, rfl⟩
  · rcases mem_insert_iff.1 hu with h | h
    · rw [h]
      exact (cone_iff h0a h0b).2 ⟨l, 0, hl, le_rfl, by simp⟩
    · rw [mem_singleton_iff.1 h]
      exact (cone_iff h0a h0b).2 ⟨0, l, le_rfl, hl, by simp⟩

theorem zero_affGe {S : Set Space} {a b : Space} (hS : S ⊆ {a, b}) (h0a : (0 : Space) ≠ a)
    (h0b : (0 : Space) ≠ b) : (0 : Space) ∈ affGe {0} S := by
  rcases subset_pair_iff_eq.1 hS with rfl | rfl | rfl | rfl
  · rw [affGe_empty]
    rfl
  · exact (cone_single_iff h0a).2 ⟨0, le_rfl, by simp⟩
  · exact (cone_single_iff h0b).2 ⟨0, le_rfl, by simp⟩
  · exact (cone_iff h0a h0b).2 ⟨0, 0, le_rfl, le_rfl, by simp⟩

/-! ### The fan -/

/-- A node twice, or the two ends of an edge. -/
def Rep (vv : ℕ → Space) (a b : Space) : Prop :=
  (∃ i, a = vv i ∧ b = vv i) ∨ ∃ i, a = vv i ∧ b = vv (i + 1)

section fan
variable {vv : ℕ → Space} {k : ℕ}

theorem rep_ne (hP : PolyCond k vv) {a b : Space} (h : Rep vv a b) :
    (0 : Space) ≠ a ∧ (0 : Space) ≠ b := by
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · exact ⟨node_ne_zero hP i, node_ne_zero hP i⟩
  · exact ⟨node_ne_zero hP i, node_ne_zero hP (i + 1)⟩

/-- A nonzero point of the cone is on the ray of a node of it, or in the open cone on an
edge. -/
theorem classify {a b x : Space} (hr : Rep vv a b) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hx : x = α • a + β • b) (hx0 : x ≠ 0) :
    (∃ m, ∃ l : ℝ, 0 < l ∧ x = l • vv m ∧ vv m ∈ ({a, b} : Set Space)) ∨
      ∃ i, a = vv i ∧ b = vv (i + 1) ∧ 0 < α ∧ 0 < β := by
  rcases hr with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · left
    refine ⟨i, α + β, ?_, by rw [hx, add_smul], by simp⟩
    rcases (add_nonneg hα hβ).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hx0
      have e1 : α = 0 := by linarith
      have e2 : β = 0 := by linarith
      rw [hx, e1, e2]
      simp
  · by_cases h1 : α = 0
    · left
      refine ⟨i + 1, β, ?_, by rw [hx, h1, zero_smul, zero_add], by simp⟩
      rcases hβ.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hx0
        rw [hx, h1, ← h]
        simp
    · by_cases h2 : β = 0
      · left
        exact ⟨i, α, lt_of_le_of_ne hα (Ne.symm h1), by rw [hx, h2, zero_smul, add_zero],
          by simp⟩
      · right
        exact ⟨i, rfl, rfl, lt_of_le_of_ne hα (Ne.symm h1), lt_of_le_of_ne hβ (Ne.symm h2)⟩

/-- The cones meet in the cone on the intersection. -/
theorem cone_inter (hk : 3 < k) (hP : PolyCond k vv) {a b c d x : Space} (h1 : Rep vv a b)
    (h2 : Rep vv c d) {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hx1 : x = α • a + β • b) (hx2 : x = γ • c + δ • d) :
    x ∈ affGe {0} (({a, b} : Set Space) ∩ {c, d}) := by
  obtain ⟨h0a, h0b⟩ := rep_ne hP h1
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_affGe inter_subset_left h0a h0b
  rcases classify h1 hα hβ hx1 hx0 with ⟨m, l, hl, e1, mem1⟩ | ⟨i, rfl, rfl, hα', hβ'⟩ <;>
    rcases classify h2 hγ hδ hx2 hx0 with ⟨m', l', hl', e2, mem2⟩ | ⟨j, rfl, rfl, hγ', hδ'⟩
  · have e := poly_ray hP m m' hl hl' (e1.symm.trans e2)
    rw [e1]
    exact ray_affGe inter_subset_left h0a h0b ⟨mem1, by rw [e]; exact mem2⟩ hl.le
  · exact (no_cone hk hP j m hl hγ' hδ' (e1.symm.trans hx2)).elim
  · exact (no_cone hk hP i m' hl' hα' hβ' (e2.symm.trans hx1)).elim
  · have hset : (({vv i, vv (i + 1)} : Set Space) ∩ {vv j, vv (j + 1)}) =
        {vv i, vv (i + 1)} := by
      rcases open_open hk hP i j hα' hβ' hγ' hδ' (hx1.symm.trans hx2) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1, ← e2, inter_self]
      · rw [← e1, ← e2, pair_comm (vv (i + 1)) (vv i), inter_self]
    rw [hset]
    exact (cone_iff h0a h0b).2 ⟨α, β, hα, hβ, hx1⟩

theorem rep_of {e : Set Space}
    (h : e ∈ Scs.edges vv ∪ {s | ∃ v ∈ Scs.nodes vv, s = {v}}) :
    ∃ a b, e = {a, b} ∧ Rep vv a b := by
  rcases h with ⟨i, rfl⟩ | ⟨v, ⟨i, rfl⟩, rfl⟩
  · exact ⟨vv i, vv (i + 1), rfl, Or.inr ⟨i, rfl, rfl⟩⟩
  · exact ⟨vv i, vv i, (pair_eq_singleton _).symm, Or.inl ⟨i, rfl, rfl⟩⟩

/-- A sequence with the closed conditions gives a fan. -/
theorem polyCond_fan (hk : 3 < k) (hP : PolyCond k vv) :
    FAN 0 (Scs.nodes vv) (Scs.edges vv) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨e, ⟨i, rfl⟩, hx⟩
    rcases (show x = vv i ∨ x = vv (i + 1) from hx) with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨i + 1, rfl⟩
  · rintro e ⟨i, rfl⟩
    exact ⟨(finite_singleton _).insert _, ncard_pair (adj_ne hk hP i)⟩
  · constructor
    · have hsub : Scs.nodes vv ⊆ vv '' (Finset.range k : Set ℕ) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨i % k, by simpa using Nat.mod_lt i (by omega), seq_same hP.1 (Nat.mod_mod _ _)⟩
      exact ((Finset.finite_toSet _).image _).subset hsub
    · exact fun h => h ⟨0, rfl⟩
  · rintro ⟨i, hi⟩
    exact node_ne_zero hP i hi.symm
  · rintro e ⟨i, rfl⟩
    show ¬ Collinear ℝ ({0} ∪ {vv i, vv (i + 1)})
    rw [singleton_union]
    exact not_collinear_of_triple (edge_triple_pos hk hP i).ne'
  · intro e1 e2 he1 he2
    obtain ⟨a, b, rfl, r1⟩ := rep_of he1
    obtain ⟨c, d, rfl, r2⟩ := rep_of he2
    obtain ⟨h0a, h0b⟩ := rep_ne hP r1
    obtain ⟨h0c, h0d⟩ := rep_ne hP r2
    ext x
    constructor
    · rintro ⟨m1, m2⟩
      obtain ⟨α, β, hα, hβ, hx1⟩ := (cone_iff h0a h0b).1 m1
      obtain ⟨γ, δ, hγ, hδ, hx2⟩ := (cone_iff h0c h0d).1 m2
      exact cone_inter hk hP r1 r2 hα hβ hγ hδ hx1 hx2
    · intro hx
      exact ⟨(cone_iff h0a h0b).2 (sub_affGe inter_subset_left h0a h0b hx),
        (cone_iff h0c h0d).2 (sub_affGe inter_subset_right h0c h0d hx)⟩

end fan

end Kepler.Sample
