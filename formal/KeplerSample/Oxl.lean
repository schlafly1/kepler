/-
The first half of the main statement, stage 26: the combinatorial part of the cell cluster
inequality (`packing/OXLZLEZ1.hl`, `packing/OXLZLEZ2.hl`).

The cells around a critical edge are described by periodic data (`CC`, Flyspeck `cc_v11`):
for each of the `card` leaves `i` an angle `azim i` and a number `gg i`, and six properties.
`BoolModel`, `BoolPrep` and `RealModel` (`cc_bool_model_v11`, `cc_bool_prep_v11`,
`cc_real_model_v11`) are the properties that the cells have.  The result is
`GRHIDFA`: for such data the sum of `gg` over a period is not negative.

The sums run over `range card`; Flyspeck's run over `0..card - 1`, which is the same when
`card ≠ 0`, as it is in `BoolModel`.  The implications of `RealModel` are curried.

The proof is not Flyspeck's (which goes through `CHQSQEY`, `LXDEYBO`, `MTMLSRF`, `UNPNFVW`,
`IPVICGW`, `RSIWAMP`, `UTEOITF`, `LUIKGMH`).  Two linear estimates (`gen`) leave three or
four 4-cells and at most six leaves; the cyclic order of the leaves is then one of seven,
each with its own estimate (`tri`, `quad`, `case34`, `case45`, `cov5a`, `cov5b`, `cov6`).
-/
import KeplerIneq.Functions
import KeplerSample.PackDefs

namespace Kepler.Sample.Oxl
open Real Finset
open Classical

/-- `cc_eps`. -/
noncomputable def ccEps : ℝ := 0.0057

/-- `cc_v11`: the data of the cells around an edge. -/
structure CC where
  /-- `cc_azim_v11` -/
  azim : ℕ → ℝ
  /-- `cc_gg_v11` -/
  gg : ℕ → ℝ
  /-- `cc_gg3a_v11` -/
  gg3a : ℕ → ℝ
  /-- `cc_gg3b_v11` -/
  gg3b : ℕ → ℝ
  /-- `cc_subcrit_v11` -/
  subcrit : ℕ → Prop
  /-- `cc_crit_v11` -/
  crit : ℕ → Prop
  /-- `cc_supercrit_v11` -/
  supercrit : ℕ → Prop
  /-- `cc_small_v11` -/
  small : ℕ → Prop
  /-- `cc_small_eta_v11` -/
  smallEta : ℕ → Prop
  /-- `cc_4cell_v11` -/
  four : ℕ → Prop
  /-- `cc_card_v11` -/
  card : ℕ

/-- `periodic`. -/
def Periodic {A : Type} (f : ℕ → A) (n : ℕ) : Prop := ∀ i, f (i + n) = f i

/-- `cc_hassmall_v11`. -/
def hassmall (c : CC) (i : ℕ) : Prop := c.small i ∧ c.small (i + 1)

/-- `cc_qu_v11`: a quarter. -/
def qu (c : CC) (i : ℕ) : Prop := hassmall c i ∧ c.four i ∧ c.subcrit i

/-- `cc_qx_v11`: a 4-cell that is not a quarter. -/
def qx (c : CC) (i : ℕ) : Prop := c.four i ∧ ¬ qu c i

/-- `cc_qy_v11`: no 4-cell. -/
def qy (c : CC) (i : ℕ) : Prop := ¬ c.four i

/-- `cc_bool_model_v11`. -/
structure BoolModel (c : CC) : Prop where
  card_ne : c.card ≠ 0
  per_subcrit : Periodic c.subcrit c.card
  per_crit : Periodic c.crit c.card
  per_supercrit : Periodic c.supercrit c.card
  per_small : Periodic c.small c.card
  per_smallEta : Periodic c.smallEta c.card
  per_four : Periodic c.four c.card
  crit_super : ∀ i, ¬ (c.crit i ∧ c.supercrit i)
  crit_sub : ∀ i, ¬ (c.crit i ∧ c.subcrit i)
  super_sub : ∀ i, ¬ (c.supercrit i ∧ c.subcrit i)
  four_cases : ∀ i, c.four i → c.crit i ∨ c.subcrit i ∨ c.supercrit i
  eta_small : ∀ i, c.smallEta i → c.small i

/-- `cc_bool_prep_v11`. -/
def BoolPrep (c : CC) : Prop := ∀ i, qy c i → ¬ qy c (i + 1)

/-- `cc_real_model_v11`.  The names are those of the comments in Flyspeck. -/
structure RealModel (c : CC) : Prop where
  per_azim : Periodic c.azim c.card
  per_gg : Periodic c.gg c.card
  per_gg3a : Periodic c.gg3a c.card
  per_gg3b : Periodic c.gg3b c.card
  gckb : ∀ i, 0.606 ≤ c.azim i
  azim_c4 : ∀ i, c.four i → c.azim i < 2.8
  sum_azim : ∑ i ∈ range c.card, c.azim i = 2 * π
  ox3q1h : c.card = 4 →
    (∃ i, c.four i ∧ c.crit i ∧ qu c (i + 1) ∧ qu c (i + 2) ∧ qu c (i + 3)) →
    0 ≤ ∑ i ∈ range c.card, c.gg i
  gamma_qu : ∀ i, qu c i → -ccEps ≤ c.gg i
  fhbv2 : ∀ i, qu c i → ¬ c.smallEta i → ccEps ≤ c.gg i
  fhbv2' : ∀ i, qu c i → ¬ c.smallEta (i + 1) → ccEps ≤ c.gg i
  quqy : ∀ i, qu c i → qy c (i + 1) → 0 ≤ c.gg i + c.gg3a (i + 1)
  quqy' : ∀ i, qu c (i + 1) → qy c i → 0 ≤ c.gg3b i + c.gg (i + 1)
  ztg4 : ∀ i, c.four i → Flyspeck.a_spine5 + Flyspeck.b_spine5 * c.azim i ≤ c.gg i
  azim1 : ∀ i, qu c i → -0.0659 + 0.042 * c.azim i ≤ c.gg i
  gaz4 : ∀ i, qu c i → -0.0142852 + 0.00609451 * c.azim i ≤ c.gg i
  gaz6 : ∀ i, qu c i → 0.161517 - 0.119482 * c.azim i ≤ c.gg i
  gamma_qx : ∀ i, qx c i → 0 ≤ c.gg i
  g_qxd : ∀ i, qx c i → 2.3 < c.azim i → ccEps ≤ c.gg i
  gamma10 : ∀ i, qx c i → hassmall c i → qy c (i + 1) → ccEps ≤ c.gg i + c.gg3a (i + 1)
  gamma11 : ∀ i, qx c (i + 1) → hassmall c (i + 1) → qy c i → ccEps ≤ c.gg3b i + c.gg (i + 1)
  gamma8 : ∀ i, qx c i → c.small i → ¬ c.small (i + 1) → ccEps ≤ c.gg i
  gamma8b : ∀ i, qx c i → c.small (i + 1) → ¬ c.small i → ccEps ≤ c.gg i
  gaz9 : ∀ i, qx c i → hassmall c i → 0.213849 - 0.119482 * c.azim i ≤ c.gg i
  azim2 : ∀ i, qx c i → hassmall c i → c.supercrit i →
    0.00457511 + 0.00609451 * c.azim i ≤ c.gg i
  cell23 : ∀ i, qy c i → c.gg3a i + c.gg3b i ≤ c.gg i
  g3a_nonneg : ∀ i, qy c i → 0 ≤ c.gg3a i
  g3b_nonneg : ∀ i, qy c i → 0 ≤ c.gg3b i
  cell3_008 : ∀ i, qy c i → 0.008 * c.azim i ≤ c.gg i
  pema : ∀ i, qy c i → c.smallEta i → ¬ c.smallEta (i + 1) → c.azim i < 1.074 →
    Flyspeck.a_spine5 + Flyspeck.b_spine5 * c.azim i ≤ c.gg i
  pemb : ∀ i, qy c i → ¬ c.smallEta i → c.smallEta (i + 1) → c.azim i < 1.074 →
    Flyspeck.a_spine5 + Flyspeck.b_spine5 * c.azim i ≤ c.gg i
  tew : ∀ i, qy c i → c.smallEta i → c.smallEta (i + 1) →
    Flyspeck.a_spine5 + Flyspeck.b_spine5 * c.azim i ≤ c.gg i
  txq : ∀ i, qy c i → c.smallEta i → c.smallEta (i + 1) → 1.946 ≤ c.azim i →
    c.azim i ≤ 2.089 → 3 * ccEps ≤ c.gg i

/-! ### Sums over a period -/

theorem sum_shift {f : ℕ → ℝ} {n : ℕ} (hf : Periodic f n) (j : ℕ) :
    ∑ i ∈ range n, f (j + i) = ∑ i ∈ range n, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have e : ∑ i ∈ range n, f (j + 1 + i) = ∑ i ∈ range n, f (j + (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [show j + 1 + i = j + (i + 1) by omega]
    rw [e]
    have a := Finset.sum_range_succ (fun i => f (j + i)) n
    have b := Finset.sum_range_succ' (fun i => f (j + i)) n
    have p : f (j + n) = f (j + 0) := by rw [hf j, Nat.add_zero]
    beta_reduce at a b
    linarith

/-! ### The data seen from the leaf `j` -/

/-- The data seen from the leaf `j`. -/
def shift (c : CC) (j : ℕ) : CC where
  azim := fun i => c.azim (j + i)
  gg := fun i => c.gg (j + i)
  gg3a := fun i => c.gg3a (j + i)
  gg3b := fun i => c.gg3b (j + i)
  subcrit := fun i => c.subcrit (j + i)
  crit := fun i => c.crit (j + i)
  supercrit := fun i => c.supercrit (j + i)
  small := fun i => c.small (j + i)
  smallEta := fun i => c.smallEta (j + i)
  four := fun i => c.four (j + i)
  card := c.card

variable {c : CC}

theorem shift_bool (hb : BoolModel c) (j : ℕ) : BoolModel (shift c j) where
  card_ne := hb.card_ne
  per_subcrit := fun i => by
    show c.subcrit (j + (i + c.card)) = c.subcrit (j + i)
    rw [← Nat.add_assoc]; exact hb.per_subcrit (j + i)
  per_crit := fun i => by
    show c.crit (j + (i + c.card)) = c.crit (j + i)
    rw [← Nat.add_assoc]; exact hb.per_crit (j + i)
  per_supercrit := fun i => by
    show c.supercrit (j + (i + c.card)) = c.supercrit (j + i)
    rw [← Nat.add_assoc]; exact hb.per_supercrit (j + i)
  per_small := fun i => by
    show c.small (j + (i + c.card)) = c.small (j + i)
    rw [← Nat.add_assoc]; exact hb.per_small (j + i)
  per_smallEta := fun i => by
    show c.smallEta (j + (i + c.card)) = c.smallEta (j + i)
    rw [← Nat.add_assoc]; exact hb.per_smallEta (j + i)
  per_four := fun i => by
    show c.four (j + (i + c.card)) = c.four (j + i)
    rw [← Nat.add_assoc]; exact hb.per_four (j + i)
  crit_super := fun i => hb.crit_super (j + i)
  crit_sub := fun i => hb.crit_sub (j + i)
  super_sub := fun i => hb.super_sub (j + i)
  four_cases := fun i => hb.four_cases (j + i)
  eta_small := fun i => hb.eta_small (j + i)

theorem shift_prep (hp : BoolPrep c) (j : ℕ) : BoolPrep (shift c j) := fun i => hp (j + i)

theorem shift_real (hr : RealModel c) (j : ℕ) : RealModel (shift c j) where
  per_azim := fun i => by
    show c.azim (j + (i + c.card)) = c.azim (j + i)
    rw [← Nat.add_assoc]; exact hr.per_azim (j + i)
  per_gg := fun i => by
    show c.gg (j + (i + c.card)) = c.gg (j + i)
    rw [← Nat.add_assoc]; exact hr.per_gg (j + i)
  per_gg3a := fun i => by
    show c.gg3a (j + (i + c.card)) = c.gg3a (j + i)
    rw [← Nat.add_assoc]; exact hr.per_gg3a (j + i)
  per_gg3b := fun i => by
    show c.gg3b (j + (i + c.card)) = c.gg3b (j + i)
    rw [← Nat.add_assoc]; exact hr.per_gg3b (j + i)
  gckb := fun i => hr.gckb (j + i)
  azim_c4 := fun i => hr.azim_c4 (j + i)
  sum_azim := by
    show ∑ i ∈ range c.card, c.azim (j + i) = 2 * π
    rw [sum_shift hr.per_azim]; exact hr.sum_azim
  ox3q1h := fun hn ⟨i, h⟩ => by
    show 0 ≤ ∑ i ∈ range c.card, c.gg (j + i)
    rw [sum_shift hr.per_gg]; exact hr.ox3q1h hn ⟨j + i, h⟩
  gamma_qu := fun i => hr.gamma_qu (j + i)
  fhbv2 := fun i => hr.fhbv2 (j + i)
  fhbv2' := fun i => hr.fhbv2' (j + i)
  quqy := fun i => hr.quqy (j + i)
  quqy' := fun i => hr.quqy' (j + i)
  ztg4 := fun i => hr.ztg4 (j + i)
  azim1 := fun i => hr.azim1 (j + i)
  gaz4 := fun i => hr.gaz4 (j + i)
  gaz6 := fun i => hr.gaz6 (j + i)
  gamma_qx := fun i => hr.gamma_qx (j + i)
  g_qxd := fun i => hr.g_qxd (j + i)
  gamma10 := fun i => hr.gamma10 (j + i)
  gamma11 := fun i => hr.gamma11 (j + i)
  gamma8 := fun i => hr.gamma8 (j + i)
  gamma8b := fun i => hr.gamma8b (j + i)
  gaz9 := fun i => hr.gaz9 (j + i)
  azim2 := fun i => hr.azim2 (j + i)
  cell23 := fun i => hr.cell23 (j + i)
  g3a_nonneg := fun i => hr.g3a_nonneg (j + i)
  g3b_nonneg := fun i => hr.g3b_nonneg (j + i)
  cell3_008 := fun i => hr.cell3_008 (j + i)
  pema := fun i => hr.pema (j + i)
  pemb := fun i => hr.pemb (j + i)
  tew := fun i => hr.tew (j + i)
  txq := fun i => hr.txq (j + i)

/-! ### The leaves one at a time -/

theorem a_val : Flyspeck.a_spine5 = 0.0560305 := by unfold Flyspeck.a_spine5; norm_num

theorem b_val : Flyspeck.b_spine5 = -0.0445813 := by unfold Flyspeck.b_spine5; norm_num

theorem ztg (hr : RealModel c) (i : ℕ) (h : c.four i) :
    0.0560305 - 0.0445813 * c.azim i ≤ c.gg i := by
  have := hr.ztg4 i h
  rw [a_val, b_val] at this
  linarith

theorem yab (hr : RealModel c) (i : ℕ) (hy : qy c i) (haz : c.azim i < 1.074)
    (hse : c.smallEta i ∨ c.smallEta (i + 1)) : 0.0560305 - 0.0445813 * c.azim i ≤ c.gg i := by
  have key : Flyspeck.a_spine5 + Flyspeck.b_spine5 * c.azim i ≤ c.gg i := by
    by_cases e0 : c.smallEta i
    · by_cases e1 : c.smallEta (i + 1)
      · exact hr.tew i hy e0 e1
      · exact hr.pema i hy e0 e1 haz
    · rcases hse with h | h
      · exact absurd h e0
      · exact hr.pemb i hy e0 h haz
  rw [a_val, b_val] at key
  linarith

theorem fourUX (i : ℕ) (h : c.four i) : qu c i ∨ qx c i := by
  by_cases hq : qu c i
  · exact Or.inl hq
  · exact Or.inr ⟨h, hq⟩

theorem covA (hr : RealModel c) (i : ℕ) (hf : c.four i) (hy : qy c (i + 1)) :
    0 ≤ c.gg i + c.gg3a (i + 1) := by
  rcases fourUX i hf with u | x
  · exact hr.quqy i u hy
  · have := hr.gamma_qx i x
    have := hr.g3a_nonneg (i + 1) hy
    linarith

theorem covB (hr : RealModel c) (i : ℕ) (hf : c.four (i + 1)) (hy : qy c i) :
    0 ≤ c.gg3b i + c.gg (i + 1) := by
  rcases fourUX (i + 1) hf with u | x
  · exact hr.quqy' i u hy
  · have := hr.gamma_qx (i + 1) x
    have := hr.g3b_nonneg i hy
    linarith

theorem strongA (hr : RealModel c) (i : ℕ) (hx : qx c i) (hs : c.small i) (hy : qy c (i + 1)) :
    ccEps ≤ c.gg i + c.gg3a (i + 1) := by
  by_cases h : c.small (i + 1)
  · exact hr.gamma10 i hx ⟨hs, h⟩ hy
  · have := hr.gamma8 i hx hs h
    have := hr.g3a_nonneg (i + 1) hy
    linarith

theorem strongB (hr : RealModel c) (i : ℕ) (hx : qx c (i + 1)) (hs : c.small (i + 1 + 1))
    (hy : qy c i) : ccEps ≤ c.gg3b i + c.gg (i + 1) := by
  by_cases h : c.small (i + 1)
  · exact hr.gamma11 i hx ⟨h, hs⟩ hy
  · have := hr.gamma8b (i + 1) hx hs h
    have := hr.g3b_nonneg i hy
    linarith

theorem quneg (hr : RealModel c) (i : ℕ) (hf : c.four i) (hneg : c.gg i < 0) :
    qu c i ∧ c.small i ∧ c.small (i + 1) ∧ c.smallEta i ∧ c.smallEta (i + 1) ∧
      -ccEps ≤ c.gg i := by
  have E : ccEps = 0.0057 := rfl
  rcases fourUX i hf with u | x
  · refine ⟨u, u.1.1, u.1.2, ?_, ?_, hr.gamma_qu i u⟩
    · by_contra h
      have := hr.fhbv2 i u h
      linarith
    · by_contra h
      have := hr.fhbv2' i u h
      linarith
  · have := hr.gamma_qx i x
    linarith

theorem qu_per (hb : BoolModel c) (i : ℕ) : qu c (i + c.card) = qu c i := by
  unfold qu hassmall
  rw [hb.per_small i, hb.per_four i, hb.per_subcrit i,
    show i + c.card + 1 = (i + 1) + c.card by omega, hb.per_small (i + 1)]

/-- The values at the end of a period. -/
theorem wrapN (hb : BoolModel c) (hr : RealModel c) (m : ℕ) (hn : c.card = m) :
    c.four m = c.four 0 ∧ c.gg3a m = c.gg3a 0 ∧ c.smallEta m = c.smallEta 0 ∧
      c.small m = c.small 0 ∧ qu c m = qu c 0 ∧ qu c (m + 1) = qu c 1 ∧
      qu c (m + 2) = qu c 2 := by
  subst hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hb.per_four 0; rwa [Nat.zero_add] at this
  · have := hr.per_gg3a 0; rwa [Nat.zero_add] at this
  · have := hb.per_smallEta 0; rwa [Nat.zero_add] at this
  · have := hb.per_small 0; rwa [Nat.zero_add] at this
  · have := qu_per hb 0; rwa [Nat.zero_add] at this
  · have := qu_per hb 1; rwa [Nat.add_comm] at this
  · have := qu_per hb 2; rwa [Nat.add_comm] at this

/-! ### Three 4-cells and nothing else -/

theorem cellP (hr : RealModel c) (i : ℕ) (h : c.four i) :
    c.azim i < 2.8 ∧ ((-0.0057 ≤ c.gg i ∧ -0.0659 + 0.042 * c.azim i ≤ c.gg i) ∨
      (0 ≤ c.gg i ∧ c.azim i ≤ 2.3) ∨ 0.0057 ≤ c.gg i) := by
  have E : ccEps = 0.0057 := rfl
  refine ⟨hr.azim_c4 i h, ?_⟩
  rcases fourUX i h with u | x
  · left
    have := hr.gamma_qu i u
    exact ⟨by linarith, hr.azim1 i u⟩
  · right
    rcases le_or_gt (c.azim i) 2.3 with t | t
    · exact Or.inl ⟨hr.gamma_qx i x, t⟩
    · have := hr.g_qxd i x t
      exact Or.inr (by linarith)

theorem tri_real {a1 a2 a3 g1 g2 g3 : ℝ} (hs : a1 + a2 + a3 = 2 * π)
    (P1 : a1 < 2.8 ∧ ((-0.0057 ≤ g1 ∧ -0.0659 + 0.042 * a1 ≤ g1) ∨ (0 ≤ g1 ∧ a1 ≤ 2.3) ∨
      0.0057 ≤ g1))
    (P2 : a2 < 2.8 ∧ ((-0.0057 ≤ g2 ∧ -0.0659 + 0.042 * a2 ≤ g2) ∨ (0 ≤ g2 ∧ a2 ≤ 2.3) ∨
      0.0057 ≤ g2))
    (P3 : a3 < 2.8 ∧ ((-0.0057 ≤ g3 ∧ -0.0659 + 0.042 * a3 ≤ g3) ∨ (0 ≤ g3 ∧ a3 ≤ 2.3) ∨
      0.0057 ≤ g3)) : 0 ≤ g1 + g2 + g3 := by
  have p := pi_gt_d2
  obtain ⟨h1, P1⟩ := P1
  obtain ⟨h2, P2⟩ := P2
  obtain ⟨h3, P3⟩ := P3
  rcases P1 with ⟨u1, v1⟩ | ⟨x1, y1⟩ | z1 <;> rcases P2 with ⟨u2, v2⟩ | ⟨x2, y2⟩ | z2 <;>
    rcases P3 with ⟨u3, v3⟩ | ⟨x3, y3⟩ | z3 <;> linarith

theorem tri (hr : RealModel c) (hn : c.card = 3) (hall : ∀ i, c.four i) :
    0 ≤ ∑ i ∈ range c.card, c.gg i := by
  have hS : ∑ i ∈ range c.card, c.gg i = c.gg 0 + c.gg 1 + c.gg 2 := by
    rw [hn]; simp [Finset.sum_range_succ]
  have hA : c.azim 0 + c.azim 1 + c.azim 2 = 2 * π := by
    rw [← hr.sum_azim, hn]; simp [Finset.sum_range_succ]
  rw [hS]
  exact tri_real hA (cellP hr 0 (hall 0)) (cellP hr 1 (hall 1)) (cellP hr 2 (hall 2))

/-! ### Four 4-cells and nothing else -/

theorem cell4s (hb : BoolModel c) (hr : RealModel c) (i : ℕ) (hf : c.four i)
    (hs : hassmall c i) :
    (qu c i ∧ -0.0659 + 0.042 * c.azim i ≤ c.gg i ∧
        -0.0142852 + 0.00609451 * c.azim i ≤ c.gg i ∧
        0.161517 - 0.119482 * c.azim i ≤ c.gg i) ∨
      (0.213849 - 0.119482 * c.azim i ≤ c.gg i ∧
        (c.crit i ∨ 0.00457511 + 0.00609451 * c.azim i ≤ c.gg i)) := by
  by_cases hq : qu c i
  · exact Or.inl ⟨hq, hr.azim1 i hq, hr.gaz4 i hq, hr.gaz6 i hq⟩
  · have hx : qx c i := ⟨hf, hq⟩
    refine Or.inr ⟨hr.gaz9 i hx hs, ?_⟩
    rcases hb.four_cases i hf with h | h | h
    · exact Or.inl h
    · exact absurd ⟨hs, hf, h⟩ hq
    · exact Or.inr (hr.azim2 i hx hs h)

/-- The bound of a 4-cell from the property `small` of its two leaves. -/
noncomputable def lowS (p q : Prop) : ℝ :=
  if p then (if q then -0.0057 else 0.0057) else (if q then 0.0057 else 0)

theorem cellS (hr : RealModel c) (i : ℕ) (hf : c.four i) :
    lowS (c.small i) (c.small (i + 1)) ≤ c.gg i := by
  have E : ccEps = 0.0057 := rfl
  unfold lowS
  by_cases a : c.small i <;> by_cases b : c.small (i + 1) <;> simp only [a, b, ↓reduceIte]
  · rcases fourUX i hf with u | x
    · have := hr.gamma_qu i u; linarith
    · have := hr.gamma_qx i x; linarith
  · have := hr.gamma8 i ⟨hf, fun hq => b hq.1.2⟩ a b; linarith
  · have := hr.gamma8b i ⟨hf, fun hq => a hq.1.1⟩ b a; linarith
  · exact hr.gamma_qx i ⟨hf, fun hq => a hq.1.1⟩

set_option maxHeartbeats 1600000 in
theorem quad (hb : BoolModel c) (hr : RealModel c) (hn : c.card = 4) (hall : ∀ i, c.four i) :
    0 ≤ ∑ i ∈ range c.card, c.gg i := by
  have hS : ∑ i ∈ range c.card, c.gg i = c.gg 0 + c.gg 1 + c.gg 2 + c.gg 3 := by
    rw [hn]; simp [Finset.sum_range_succ]
  have hA : c.azim 0 + c.azim 1 + c.azim 2 + c.azim 3 = 2 * π := by
    rw [← hr.sum_azim, hn]; simp [Finset.sum_range_succ]
  obtain ⟨-, -, -, w4, q4, q5, q6⟩ := wrapN hb hr 4 hn
  have Q4 : qu c 4 ↔ qu c 0 := by rw [q4]
  have Q5 : qu c 5 ↔ qu c 1 := by rw [show qu c 5 = qu c 1 from q5]
  have Q6 : qu c 6 ↔ qu c 2 := by rw [show qu c 6 = qu c 2 from q6]
  by_cases allsm : c.small 0 ∧ c.small 1 ∧ c.small 2 ∧ c.small 3
  · obtain ⟨s0, s1, s2, s3⟩ := allsm
    have s4 : c.small 4 := by rw [w4]; exact s0
    have A0 := cell4s hb hr 0 (hall 0) ⟨s0, s1⟩
    have A1 := cell4s hb hr 1 (hall 1) ⟨s1, s2⟩
    have A2 := cell4s hb hr 2 (hall 2) ⟨s2, s3⟩
    have A3 := cell4s hb hr 3 (hall 3) ⟨s3, s4⟩
    have hox : ∀ i, c.crit i → qu c (i + 1) → qu c (i + 2) → qu c (i + 3) →
        0 ≤ c.gg 0 + c.gg 1 + c.gg 2 + c.gg 3 := fun i a b d e => by
      rw [← hS]; exact hr.ox3q1h hn ⟨i, hall i, a, b, d, e⟩
    rw [hS]
    have p1 := pi_gt_d4
    have p2 := pi_lt_d6
    rcases A0 with ⟨u0, a0, b0, d0⟩ | ⟨y0, z0⟩ <;> rcases A1 with ⟨u1, a1, b1, d1⟩ | ⟨y1, z1⟩ <;>
      rcases A2 with ⟨u2, a2, b2, d2⟩ | ⟨y2, z2⟩ <;>
      rcases A3 with ⟨u3, a3, b3, d3⟩ | ⟨y3, z3⟩ <;>
      first
      | linarith
      | (rcases z0 with z | z; exacts [hox 0 z u1 u2 u3, by linarith])
      | (rcases z1 with z | z; exacts [hox 1 z u2 u3 (Q4.2 u0), by linarith])
      | (rcases z2 with z | z; exacts [hox 2 z u3 (Q4.2 u0) (Q5.2 u1), by linarith])
      | (rcases z3 with z | z; exacts [hox 3 z (Q4.2 u0) (Q5.2 u1) (Q6.2 u2), by linarith])
  · have C0 := cellS hr 0 (hall 0)
    have C1 := cellS hr 1 (hall 1)
    have C2 := cellS hr 2 (hall 2)
    have C3 := cellS hr 3 (hall 3)
    rw [show c.small (3 + 1) = c.small 0 from w4] at C3
    rw [hS]
    by_cases s0 : c.small 0 <;> by_cases s1 : c.small 1 <;> by_cases s2 : c.small 2 <;>
      by_cases s3 : c.small 3 <;>
      first
      | (simp only [lowS, s0, s1, s2, s3, ↓reduceIte] at C0 C1 C2 C3; linarith)
      | exact absurd ⟨s0, s1, s2, s3⟩ allsm

/-! ### One leaf without a 4-cell -/

set_option maxHeartbeats 800000 in
theorem case34 (hb : BoolModel c) (hr : RealModel c) (hn : c.card = 4) (f0 : ¬ c.four 0)
    (f1 : c.four 1) (f2 : c.four 2) (f3 : c.four 3) : 0 ≤ ∑ i ∈ range c.card, c.gg i := by
  have E : ccEps = 0.0057 := rfl
  have hS : ∑ i ∈ range c.card, c.gg i = c.gg 0 + c.gg 1 + c.gg 2 + c.gg 3 := by
    rw [hn]; simp [Finset.sum_range_succ]
  have hA : c.azim 0 + c.azim 1 + c.azim 2 + c.azim 3 = 2 * π := by
    rw [← hr.sum_azim, hn]; simp [Finset.sum_range_succ]
  obtain ⟨w4, wa, we, -, -, -, -⟩ := wrapN hb hr 4 hn
  have y0 : qy c 0 := f0
  have y4 : qy c 4 := by show ¬ c.four 4; rw [w4]; exact f0
  have k1 := hr.cell23 0 y0
  have k2 := hr.g3a_nonneg 0 y0
  have k3 := hr.g3b_nonneg 0 y0
  have k4 := hr.cell3_008 0 y0
  have B1 : 0 ≤ c.gg3b 0 + c.gg 1 := covB hr 0 f1 y0
  have B3 : 0 ≤ c.gg 3 + c.gg3a 0 := by
    have t : 0 ≤ c.gg 3 + c.gg3a 4 := covA hr 3 f3 y4
    rwa [wa] at t
  rw [hS]
  rcases le_or_gt 0 (c.gg 2) with hneg | hneg
  · linarith
  obtain ⟨u2, s2, s3, e2, e3, l2⟩ := quneg hr 2 f2 hneg
  rcases fourUX 1 f1 with u1 | x1
  swap
  · have t : ccEps ≤ c.gg3b 0 + c.gg 1 := strongB hr 0 x1 s2 y0
    linarith
  rcases fourUX 3 f3 with u3 | x3
  swap
  · have t : ccEps ≤ c.gg 3 + c.gg3a 4 := strongA hr 3 x3 s3 y4
    rw [wa] at t
    linarith
  by_cases e1 : c.smallEta 1
  swap
  · have := hr.fhbv2 1 u1 e1
    linarith
  by_cases e0 : c.smallEta 0
  swap
  · have := hr.fhbv2' 3 u3 (by show ¬ c.smallEta 4; rw [we]; exact e0)
    linarith
  have a1 := hr.azim1 1 u1
  have a2 := hr.azim1 2 u2
  have a3 := hr.azim1 3 u3
  have d1 := hr.gaz6 1 u1
  have d2 := hr.gaz6 2 u2
  have d3 := hr.gaz6 3 u3
  have l1 := hr.gamma_qu 1 u1
  have l3 := hr.gamma_qu 3 u3
  rcases lt_or_ge (c.azim 0) 1.946 with h | h
  · linarith [pi_gt_d4]
  rcases le_or_gt (c.azim 0) 2.089 with h' | h'
  · have := hr.txq 0 y0 e0 e1 h h'
    linarith
  · linarith [pi_lt_d4]

set_option maxHeartbeats 800000 in
theorem case45 (hb : BoolModel c) (hr : RealModel c) (hn : c.card = 5) (f0 : ¬ c.four 0)
    (f1 : c.four 1) (f2 : c.four 2) (f3 : c.four 3) (f4 : c.four 4) :
    0 ≤ ∑ i ∈ range c.card, c.gg i := by
  have E : ccEps = 0.0057 := rfl
  have hS : ∑ i ∈ range c.card, c.gg i = c.gg 0 + c.gg 1 + c.gg 2 + c.gg 3 + c.gg 4 := by
    rw [hn]; simp [Finset.sum_range_succ]
  have hA : c.azim 0 + c.azim 1 + c.azim 2 + c.azim 3 + c.azim 4 = 2 * π := by
    rw [← hr.sum_azim, hn]; simp [Finset.sum_range_succ]
  obtain ⟨w5, wa, we, -, -, -, -⟩ := wrapN hb hr 5 hn
  have y0 : qy c 0 := f0
  have y5 : qy c 5 := by show ¬ c.four 5; rw [w5]; exact f0
  have k1 := hr.cell23 0 y0
  have k2 := hr.g3a_nonneg 0 y0
  have k3 := hr.g3b_nonneg 0 y0
  have k4 := hr.cell3_008 0 y0
  have z1 := ztg hr 1 f1
  have z2 := ztg hr 2 f2
  have z3 := ztg hr 3 f3
  have z4 := ztg hr 4 f4
  have p2 := pi_lt_d4
  rw [hS]
  rcases le_or_gt 1.07 (c.azim 0) with haz | haz
  · linarith
  have B1 : 0 ≤ c.gg3b 0 + c.gg 1 := covB hr 0 f1 y0
  have B4 : 0 ≤ c.gg 4 + c.gg3a 0 := by
    have t : 0 ≤ c.gg 4 + c.gg3a 5 := covA hr 4 f4 y5
    rwa [wa] at t
  have CA : 0 ≤ c.gg 2 + (c.gg3b 0 + c.gg 1) ∨ c.smallEta 1 := by
    rcases le_or_gt 0 (c.gg 2) with hneg | hneg
    · left; linarith
    obtain ⟨u2, s2, s3, -, -, l2⟩ := quneg hr 2 f2 hneg
    rcases fourUX 1 f1 with u1 | x1
    · by_cases e1 : c.smallEta 1
      · right; exact e1
      · left
        have := hr.fhbv2 1 u1 e1
        linarith
    · left
      have t : ccEps ≤ c.gg3b 0 + c.gg 1 := strongB hr 0 x1 s2 y0
      linarith
  have CB : 0 ≤ c.gg 3 + (c.gg 4 + c.gg3a 0) ∨ c.smallEta 0 := by
    rcases le_or_gt 0 (c.gg 3) with hneg | hneg
    · left; linarith
    obtain ⟨u3, s3, s4, -, -, l3⟩ := quneg hr 3 f3 hneg
    rcases fourUX 4 f4 with u4 | x4
    · by_cases e0 : c.smallEta 0
      · right; exact e0
      · left
        have := hr.fhbv2' 4 u4 (by show ¬ c.smallEta 5; rw [we]; exact e0)
        linarith
    · left
      have t : ccEps ≤ c.gg 4 + c.gg3a 5 := strongA hr 4 x4 s4 y5
      rw [wa] at t
      linarith
  have fin : c.smallEta 0 ∨ c.smallEta 1 →
      0 ≤ c.gg 0 + c.gg 1 + c.gg 2 + c.gg 3 + c.gg 4 := fun h => by
    have := yab hr 0 y0 (by linarith) h
    linarith
  rcases CA with a | a
  · rcases CB with b | b
    · linarith
    · exact fin (Or.inl b)
  · exact fin (Or.inr a)

/-! ### Every 4-cell next to a leaf without one -/

theorem cov5a (hb : BoolModel c) (hr : RealModel c) (hn : c.card = 5) (f0 : ¬ c.four 0)
    (f1 : c.four 1) (f2 : ¬ c.four 2) (f3 : c.four 3) (f4 : c.four 4) :
    0 ≤ ∑ i ∈ range c.card, c.gg i := by
  have hS : ∑ i ∈ range c.card, c.gg i = c.gg 0 + c.gg 1 + c.gg 2 + c.gg 3 + c.gg 4 := by
    rw [hn]; simp [Finset.sum_range_succ]
  obtain ⟨w5, wa, -, -, -, -, -⟩ := wrapN hb hr 5 hn
  have y0 : qy c 0 := f0
  have y2 : qy c 2 := f2
  have y5 : qy c 5 := by show ¬ c.four 5; rw [w5]; exact f0
  have k1 := hr.cell23 0 y0
  have k3 := hr.g3b_nonneg 0 y0
  have m1 := hr.cell23 2 y2
  have m2 := hr.g3a_nonneg 2 y2
  have B1 : 0 ≤ c.gg3b 0 + c.gg 1 := covB hr 0 f1 y0
  have B3 : 0 ≤ c.gg3b 2 + c.gg 3 := covB hr 2 f3 y2
  have B4 : 0 ≤ c.gg 4 + c.gg3a 0 := by
    have t : 0 ≤ c.gg 4 + c.gg3a 5 := covA hr 4 f4 y5
    rwa [wa] at t
  rw [hS]
  linarith

theorem cov5b (hr : RealModel c) (hn : c.card = 5) (f0 : ¬ c.four 0)
    (f1 : c.four 1) (f2 : c.four 2) (f3 : ¬ c.four 3) (f4 : c.four 4) :
    0 ≤ ∑ i ∈ range c.card, c.gg i := by
  have hS : ∑ i ∈ range c.card, c.gg i = c.gg 0 + c.gg 1 + c.gg 2 + c.gg 3 + c.gg 4 := by
    rw [hn]; simp [Finset.sum_range_succ]
  have y0 : qy c 0 := f0
  have y3 : qy c 3 := f3
  have k1 := hr.cell23 0 y0
  have k2 := hr.g3a_nonneg 0 y0
  have m1 := hr.cell23 3 y3
  have B1 : 0 ≤ c.gg3b 0 + c.gg 1 := covB hr 0 f1 y0
  have B2 : 0 ≤ c.gg 2 + c.gg3a 3 := covA hr 2 f2 y3
  have B4 : 0 ≤ c.gg3b 3 + c.gg 4 := covB hr 3 f4 y3
  rw [hS]
  linarith

theorem cov6 (hr : RealModel c) (hn : c.card = 6) (f0 : ¬ c.four 0)
    (f1 : c.four 1) (f2 : ¬ c.four 2) (f3 : c.four 3) (f4 : ¬ c.four 4) (f5 : c.four 5) :
    0 ≤ ∑ i ∈ range c.card, c.gg i := by
  have hS : ∑ i ∈ range c.card, c.gg i =
      c.gg 0 + c.gg 1 + c.gg 2 + c.gg 3 + c.gg 4 + c.gg 5 := by
    rw [hn]; simp [Finset.sum_range_succ]
  have y0 : qy c 0 := f0
  have y2 : qy c 2 := f2
  have y4 : qy c 4 := f4
  have k1 := hr.cell23 0 y0
  have k2 := hr.g3a_nonneg 0 y0
  have m1 := hr.cell23 2 y2
  have m2 := hr.g3a_nonneg 2 y2
  have n1 := hr.cell23 4 y4
  have n2 := hr.g3a_nonneg 4 y4
  have B1 : 0 ≤ c.gg3b 0 + c.gg 1 := covB hr 0 f1 y0
  have B3 : 0 ≤ c.gg3b 2 + c.gg 3 := covB hr 2 f3 y2
  have B5 : 0 ≤ c.gg3b 4 + c.gg 5 := covB hr 4 f5 y4
  rw [hS]
  linarith

/-! ### The number of 4-cells -/

/-- `1` at a 4-cell, `0` elsewhere. -/
noncomputable def cF (c : CC) (i : ℕ) : ℝ := if c.four i then 1 else 0

theorem cF_or (c : CC) (i : ℕ) : (c.four i ∧ cF c i = 1) ∨ (¬ c.four i ∧ cF c i = 0) := by
  by_cases h : c.four i
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨h, if_neg h⟩

theorem cF_le (c : CC) (i : ℕ) : cF c i ≤ 1 := by
  rcases cF_or c i with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> norm_num

theorem cF_per (hb : BoolModel c) : Periodic (cF c) c.card := fun i => by
  unfold cF; rw [hb.per_four i]

theorem prepR (hp : BoolPrep c) (i : ℕ) : 1 ≤ cF c i + cF c (i + 1) := by
  rcases cF_or c i with ⟨h, e⟩ | ⟨h, e⟩
  · rcases cF_or c (i + 1) with ⟨_, e'⟩ | ⟨_, e'⟩ <;> linarith
  · rcases cF_or c (i + 1) with ⟨_, e'⟩ | ⟨h', _⟩
    · linarith
    · exact absurd h' (hp i h)

/-- Two linear estimates, and the leaves without a 4-cell are not more than the 4-cells. -/
theorem gen (hb : BoolModel c) (hp : BoolPrep c) (hr : RealModel c) :
    -0.0142852 * (∑ i ∈ range c.card, cF c i) + 0.00609451 * (2 * π) ≤
        ∑ i ∈ range c.card, c.gg i ∧
      0.0242305 * (∑ i ∈ range c.card, cF c i) + (-0.0445813) * (2 * π) + c.card * 0.0318 ≤
        ∑ i ∈ range c.card, c.gg i ∧
      (c.card : ℝ) - ∑ i ∈ range c.card, cF c i ≤ ∑ i ∈ range c.card, cF c i := by
  have E : ccEps = 0.0057 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have h : ∑ i ∈ range c.card, (-0.0142852 * cF c i + 0.00609451 * c.azim i) ≤
        ∑ i ∈ range c.card, c.gg i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have g0 := hr.gckb i
      rcases cF_or c i with ⟨hf, e⟩ | ⟨hf, e⟩
      · rw [e]
        have := hr.azim_c4 i hf
        rcases fourUX i hf with u | x
        · have := hr.gaz4 i u
          linarith
        · have := hr.gamma_qx i x
          rcases le_or_gt (c.azim i) 2.3 with t | t
          · linarith
          · have := hr.g_qxd i x t
            linarith
      · rw [e]
        have := hr.cell3_008 i hf
        linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr.sum_azim] at h
    exact h
  · have h : ∑ i ∈ range c.card, (0.0242305 * cF c i + (-0.0445813) * c.azim i + 0.0318) ≤
        ∑ i ∈ range c.card, c.gg i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have g0 := hr.gckb i
      rcases cF_or c i with ⟨hf, e⟩ | ⟨hf, e⟩
      · rw [e]
        have := ztg hr i hf
        linarith
      · rw [e]
        have := hr.cell3_008 i hf
        linarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hr.sum_azim, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h
  · have h : ∑ i ∈ range c.card, (1 - cF c i) ≤ ∑ i ∈ range c.card, cF c (1 + i) :=
      Finset.sum_le_sum fun i _ => by
        have := prepR hp i
        rw [Nat.add_comm 1 i]
        linarith
    rw [sum_shift (cF_per hb) 1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at h
    exact h

/-! ### The result -/

set_option maxHeartbeats 3200000 in
theorem core (hb : BoolModel c) (hp : BoolPrep c) (hr : RealModel c)
    (h0 : (∀ i, c.four i) ∨ ¬ c.four 0) : 0 ≤ ∑ i ∈ range c.card, c.gg i := by
  obtain ⟨I1, I2, I3⟩ := gen hb hp hr
  rcases le_or_gt 0 (∑ i ∈ range c.card, c.gg i) with hS | hS
  · exact hS
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have hn7 : c.card < 7 := by
    by_contra h
    have h' : (7 : ℝ) ≤ c.card := by exact_mod_cast not_lt.1 h
    linarith
  have hn1 := hb.card_ne
  have wc : cF c c.card = cF c 0 := by
    have := cF_per hb 0
    rwa [Nat.zero_add] at this
  obtain ⟨S, hSd⟩ : ∃ S, S = ∑ i ∈ range c.card, c.gg i := ⟨_, rfl⟩
  rw [← hSd] at I1 I2 hS ⊢
  obtain ⟨n, hn⟩ : ∃ n, n = c.card := ⟨_, rfl⟩
  rw [← hn] at I1 I2 I3 hn7 hn1 wc
  have q : ∀ i, 1 ≤ cF c i + cF c (i + 1) := prepR hp
  rcases h0 with hall | h0
  · have eF : ∀ i, cF c i = 1 := fun i => if_pos (hall i)
    interval_cases n <;>
      try simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, eF,
        Nat.cast_ofNat, Nat.cast_one] at I1 I2 I3
    · exact absurd rfl hn1
    · linarith
    · linarith
    · rw [hSd]; exact tri hr hn.symm hall
    · rw [hSd]; exact quad hb hr hn.symm hall
    · linarith
    · linarith
  · have e0 : cF c 0 = 0 := if_neg h0
    rw [e0] at wc
    have l1 := cF_le c 1
    have l2 := cF_le c 2
    have q0 : 1 ≤ cF c 0 + cF c 1 := q 0
    have q1 : 1 ≤ cF c 1 + cF c 2 := q 1
    have q2 : 1 ≤ cF c 2 + cF c 3 := q 2
    have q3 : 1 ≤ cF c 3 + cF c 4 := q 3
    have q4 : 1 ≤ cF c 4 + cF c 5 := q 4
    have q5 : 1 ≤ cF c 5 + cF c 6 := q 5
    interval_cases n <;>
      (try simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.cast_ofNat, Nat.cast_one] at I1 I2 I3)
    · exact absurd rfl hn1
    · linarith
    · linarith
    · linarith
    · rcases cF_or c 1 with ⟨f1, e1⟩ | ⟨f1, e1⟩ <;> rcases cF_or c 2 with ⟨f2, e2⟩ | ⟨f2, e2⟩ <;>
        rcases cF_or c 3 with ⟨f3, e3⟩ | ⟨f3, e3⟩ <;>
        first
        | (rw [hSd]; exact case34 hb hr hn.symm h0 f1 f2 f3)
        | linarith
    · rcases cF_or c 1 with ⟨f1, e1⟩ | ⟨f1, e1⟩ <;> rcases cF_or c 2 with ⟨f2, e2⟩ | ⟨f2, e2⟩ <;>
        rcases cF_or c 3 with ⟨f3, e3⟩ | ⟨f3, e3⟩ <;>
        rcases cF_or c 4 with ⟨f4, e4⟩ | ⟨f4, e4⟩ <;>
        first
        | (rw [hSd]; exact case45 hb hr hn.symm h0 f1 f2 f3 f4)
        | (rw [hSd]; exact cov5a hb hr hn.symm h0 f1 f2 f3 f4)
        | (rw [hSd]; exact cov5b hr hn.symm h0 f1 f2 f3 f4)
        | linarith
    · rcases cF_or c 1 with ⟨f1, e1⟩ | ⟨f1, e1⟩ <;> rcases cF_or c 2 with ⟨f2, e2⟩ | ⟨f2, e2⟩ <;>
        rcases cF_or c 3 with ⟨f3, e3⟩ | ⟨f3, e3⟩ <;>
        rcases cF_or c 4 with ⟨f4, e4⟩ | ⟨f4, e4⟩ <;>
        rcases cF_or c 5 with ⟨f5, e5⟩ | ⟨f5, e5⟩ <;>
        first
        | (rw [hSd]; exact cov6 hr hn.symm h0 f1 f2 f3 f4 f5)
        | linarith

/-- `GRHIDFA`: the sum of `gg` over a period is not negative. -/
theorem GRHIDFA (c : CC) (hb : BoolModel c) (hp : BoolPrep c) (hr : RealModel c) :
    0 ≤ ∑ i ∈ range c.card, c.gg i := by
  by_cases h : ∀ i, c.four i
  · exact core hb hp hr (Or.inl h)
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have k := core (shift_bool hb j) (shift_prep hp j) (shift_real hr j) (Or.inr hj)
    have e : ∑ i ∈ range c.card, c.gg (j + i) = ∑ i ∈ range c.card, c.gg i :=
      sum_shift hr.per_gg j
    rw [← e]
    exact k

end Kepler.Sample.Oxl
