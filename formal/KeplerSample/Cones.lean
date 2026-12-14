/-
Sample port, fifth part: towards Flyspeck's `GGRLKHP`.  The cones over the edges of a fan.

* `edge_cone`: the cone `aff_ge {0} e` over an edge is closed, and closed under multiplication
  by positive numbers;
* `cone_avoid_rcone`: such a cone that does not contain `v` stays out of a circular cone
  `rcone_fan 0 v eps` around `v`, for some `eps < 1`;
* `cone_sep`: such a cone that meets the cone over `v, u` only at `0` stays at a distance from it
  that grows linearly;
* `node_notMem_cone`, `cones_inter`: what the intersection property `fan7` gives.

Flyspeck has these in `fan/topology.hl` (`closed_aff_ge_fan`, the lemmas on `rcone_fan`, ...).
-/
import KeplerSample.Triple

namespace Kepler.Sample
open Set Function Real Metric

/-- A closed set that contains `0` and is closed under multiplication by positive numbers. -/
def IsCone0 (C : Set Space) : Prop :=
  IsClosed C ∧ (0 : Space) ∈ C ∧ ∀ p ∈ C, ∀ c : ℝ, 0 < c → c • p ∈ C

theorem affGe_pair_iff {a b p : Space} (h0a : (0 : Space) ≠ a) (h0b : (0 : Space) ≠ b)
    (hab : a ≠ b) :
    p ∈ affGe {0} {a, b} ↔ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ p = α • a + β • b := by
  constructor
  · intro hp
    obtain ⟨t1, t2, t3, h2, h3, -, rfl⟩ := mem_affGe_1_2 h0a h0b hp
    exact ⟨t2, t3, h2, h3, by rw [smul_zero, zero_add]⟩
  · rintro ⟨α, β, hα, hβ, rfl⟩
    have := mem_affGe_1_2_of h0a h0b hab (t1 := 1 - α - β) hα hβ (by ring)
    rwa [smul_zero, zero_add] at this

theorem isClosed_cone {a b : Space} (h : ¬ Collinear ℝ {0, a, b}) :
    IsClosed {p : Space | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ p = α • a + β • b} := by
  let φ : ℝ × ℝ →ₗ[ℝ] Space :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight a + (LinearMap.snd ℝ ℝ ℝ).smulRight b
  have hφ : ∀ q : ℝ × ℝ, φ q = q.1 • a + q.2 • b := fun q => by simp [φ]
  have hb0 : (0 : Space) ≠ b := ne_of_not_collinear' h
  have hinj : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨α, β⟩ hq
    rw [hφ] at hq
    have key : α = 0 := by
      by_contra hα
      apply h
      have h1 : α • a = -(β • b) := eq_neg_of_add_eq_zero_left hq
      have : a - 0 = (α⁻¹ * -β) • (b - 0) := by
        rw [sub_zero, sub_zero, mul_smul, neg_smul, ← h1, smul_smul, inv_mul_cancel₀ hα, one_smul]
      have hc := collinear_of_sub_eq_smul this
      rwa [pair_comm b a] at hc
    have hβ : β = 0 := by
      rw [key, zero_smul, zero_add] at hq
      rcases smul_eq_zero.1 hq with h' | h'
      · exact h'
      · exact absurd h'.symm hb0
    exact Prod.ext key hβ
  have hcl := (LinearMap.isClosedEmbedding_of_injective hinj).isClosedMap
  have hQ : IsClosed {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)
  convert hcl _ hQ using 1
  ext p
  constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩
    exact ⟨(α, β), ⟨hα, hβ⟩, hφ _⟩
  · rintro ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩
    exact ⟨α, β, hα, hβ, hφ _⟩

/-! ### Separation -/

/-- A cone that does not contain `v` stays out of a circular cone around `v`. -/
theorem cone_avoid_rcone {C : Set Space} (hC : IsCone0 C) {v : Space} (hv : v ∉ C) :
    ∃ eps : ℝ, 0 ≤ eps ∧ eps < 1 ∧ ∀ y ∈ C, y ∉ rconeFan 0 v eps := by
  obtain ⟨hcl, h0, hsc⟩ := hC
  have hη : 0 < infDist v C := (hcl.notMem_iff_infDist_pos ⟨0, h0⟩).1 hv
  have hηv : infDist v C ≤ ‖v‖ := by
    have := infDist_le_dist_of_mem (x := v) h0
    rwa [dist_zero_right] at this
  have hvpos : 0 < ‖v‖ := hη.trans_le hηv
  obtain ⟨η, hηdef⟩ : ∃ η, η = infDist v C := ⟨_, rfl⟩
  rw [← hηdef] at hη hηv
  have hle : 0 ≤ 1 - (η / ‖v‖) ^ 2 := by
    have h1 : η / ‖v‖ ≤ 1 := (div_le_one hvpos).2 hηv
    have h2 : 0 ≤ η / ‖v‖ := by positivity
    nlinarith
  have heps2 : √(1 - (η / ‖v‖) ^ 2) ^ 2 = 1 - (η / ‖v‖) ^ 2 := sq_sqrt hle
  obtain ⟨eps, hepsdef⟩ : ∃ eps, eps = √(1 - (η / ‖v‖) ^ 2) := ⟨_, rfl⟩
  rw [← hepsdef] at heps2
  have heps0 : 0 ≤ eps := by rw [hepsdef]; exact sqrt_nonneg _
  refine ⟨eps, heps0, ?_, ?_⟩
  · have h1 : 0 < (η / ‖v‖) ^ 2 := by positivity
    nlinarith
  · intro y hy hr
    have hr' : dist y 0 * dist v 0 * eps < inner ℝ (y - 0) (v - 0) := hr
    rw [sub_zero, sub_zero, dist_zero_right, dist_zero_right] at hr'
    obtain ⟨a, hadef⟩ : ∃ a, a = inner ℝ y v := ⟨_, rfl⟩
    rw [← hadef] at hr'
    have hy0 : 0 < ‖y‖ := by
      rcases (norm_nonneg y).lt_or_eq with h | h
      · exact h
      · have hy' : y = 0 := norm_eq_zero.1 h.symm
        rw [hadef, hy', inner_zero_left, norm_zero, zero_mul, zero_mul] at hr'
        exact absurd hr' (lt_irrefl _)
    have ha : 0 < a := lt_of_le_of_lt (by positivity) hr'
    have hlam : 0 < a / ‖y‖ ^ 2 := by positivity
    have hd := infDist_le_dist_of_mem (x := v) (hsc y hy _ hlam)
    rw [← hηdef] at hd
    have hsq : dist v ((a / ‖y‖ ^ 2) • y) ^ 2 = ‖v‖ ^ 2 - a ^ 2 / ‖y‖ ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right, real_inner_comm y v, ← hadef,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    have h1 : (‖y‖ * ‖v‖ * eps) ^ 2 < a ^ 2 := pow_lt_pow_left₀ hr' (by positivity) two_ne_zero
    have h2 : ‖v‖ ^ 2 * eps ^ 2 = ‖v‖ ^ 2 - η ^ 2 := by rw [heps2]; field_simp
    have h3 : ‖v‖ ^ 2 * eps ^ 2 < a ^ 2 / ‖y‖ ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      have : ‖v‖ ^ 2 * eps ^ 2 * ‖y‖ ^ 2 = (‖y‖ * ‖v‖ * eps) ^ 2 := by ring
      rw [this]; exact h1
    have h4 : η ^ 2 ≤ dist v ((a / ‖y‖ ^ 2) • y) ^ 2 := pow_le_pow_left₀ hη.le hd 2
    rw [hsq] at h4
    linarith

/-- A cone that meets the cone over `v, u` only at `0` stays at a distance from it. -/
theorem cone_sep {C : Set Space} (hC : IsCone0 C) {v u : Space}
    (h : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α • v + β • u ∈ C → α = 0 ∧ β = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → ∀ z ∈ C,
      η * (α + β) ≤ dist (α • v + β • u) z := by
  obtain ⟨hcl, h0, hsc⟩ := hC
  have hcont : ContinuousOn (fun t : ℝ => infDist (t • v + (1 - t) • u) C) (Icc 0 1) :=
    ((continuous_infDist_pt C).comp (by fun_prop)).continuousOn
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hcont
  have hpos : 0 < infDist (t0 • v + (1 - t0) • u) C := by
    rw [← hcl.notMem_iff_infDist_pos ⟨0, h0⟩]
    intro hm
    have := h _ _ ht0.1 (by linarith [ht0.2]) hm
    linarith [this.1, this.2]
  refine ⟨_, hpos, fun α β hα hβ z hz => ?_⟩
  rcases (add_nonneg hα hβ).lt_or_eq with hs | hs
  · have ht : α / (α + β) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hs).2 (by linarith)⟩
    have hm : infDist (t0 • v + (1 - t0) • u) C ≤
        infDist ((α / (α + β)) • v + (1 - α / (α + β)) • u) C := isMinOn_iff.1 hmin _ ht
    have hz' : (α + β)⁻¹ • z ∈ C := hsc z hz _ (inv_pos.2 hs)
    have hd := infDist_le_dist_of_mem (x := (α / (α + β)) • v + (1 - α / (α + β)) • u) hz'
    have e : α • v + β • u - z = (α + β) •
        ((α / (α + β)) • v + (1 - α / (α + β)) • u - (α + β)⁻¹ • z) := by
      have h1 : (α + β) * (α / (α + β)) = α := by field_simp
      have h2 : (α + β) * (1 - α / (α + β)) = β := by rw [mul_sub, mul_one, h1]; ring
      rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul, h1, h2, mul_inv_cancel₀ hs.ne',
        one_smul]
    calc infDist (t0 • v + (1 - t0) • u) C * (α + β)
        = (α + β) * infDist (t0 • v + (1 - t0) • u) C := mul_comm _ _
      _ ≤ (α + β) * dist ((α / (α + β)) • v + (1 - α / (α + β)) • u) ((α + β)⁻¹ • z) :=
          mul_le_mul_of_nonneg_left (hm.trans hd) hs.le
      _ = dist (α • v + β • u) z := by
          rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hs.le]
  · rw [← hs, mul_zero]; exact dist_nonneg

/-! ### The cones of a fan -/

section
variable {V : Set Space} {E : Set (Set Space)}

theorem edge_pair (hfan : FAN 0 V E) {e : Set Space} (he : e ∈ E) :
    ∃ a b, e = {a, b} ∧ a ∈ V ∧ b ∈ V ∧ (0 : Space) ≠ a ∧ (0 : Space) ≠ b ∧ a ≠ b ∧
      ¬ Collinear ℝ {0, a, b} := by
  obtain ⟨-, hc⟩ := hfan.2.1 e he
  obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.1 hc
  have h0 : (0 : Space) ∉ V := hfan.2.2.2.1
  have ha : a ∈ V := hfan.1 ⟨_, he, by simp⟩
  have hb : b ∈ V := hfan.1 ⟨_, he, by simp⟩
  have h6 := hfan.2.2.2.2.1 _ he
  rw [singleton_union] at h6
  exact ⟨a, b, rfl, ha, hb, fun h => h0 (h ▸ ha), fun h => h0 (h ▸ hb), hab, h6⟩

theorem edge_cone (hfan : FAN 0 V E) {e : Set Space} (he : e ∈ E) : IsCone0 (affGe {0} e) := by
  obtain ⟨a, b, rfl, -, -, h0a, h0b, hab, hcol⟩ := edge_pair hfan he
  have hset : affGe {0} {a, b} = {p : Space | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ p = α • a + β • b} := by
    ext p; exact affGe_pair_iff h0a h0b hab
  rw [hset]
  refine ⟨isClosed_cone hcol, ⟨0, 0, le_rfl, le_rfl, by simp⟩, ?_⟩
  rintro p ⟨α, β, hα, hβ, rfl⟩ c hc
  exact ⟨c * α, c * β, by positivity, by positivity, by rw [smul_add, smul_smul, smul_smul]⟩

theorem affGe_empty : affGe {(0 : Space)} ∅ = {0} := by
  ext p
  constructor
  · rintro ⟨f, rfl, -, -⟩
    rw [union_empty, finsum_mem_singleton, smul_zero]; rfl
  · intro hp
    rw [mem_singleton_iff.1 hp]
    exact ⟨fun _ => 1, by rw [union_empty, finsum_mem_singleton, smul_zero],
      fun _ h => absurd h (notMem_empty _), by rw [union_empty, finsum_mem_singleton]⟩

theorem self_mem_affGe {v : Space} (h : (0 : Space) ≠ v) : v ∈ affGe {0} {v} := by
  classical
  refine ⟨fun y => if y = v then 1 else 0, ?_, ?_, ?_⟩
  · rw [singleton_union, finsum_mem_pair h]; simp [h]
  · intro w hw; rw [mem_singleton_iff.1 hw]; simp
  · rw [singleton_union, finsum_mem_pair h]; simp [h]

/-- A node is not in the cone over an edge that it is not on. -/
theorem node_notMem_cone (hfan : FAN 0 V E) {v : Space} (hv : v ∈ V) {e : Set Space}
    (he : e ∈ E) (hve : v ∉ e) : v ∉ affGe {0} e := by
  intro hm
  have h7 := hfan.2.2.2.2.2 {v} e (Or.inr ⟨v, hv, rfl⟩) (Or.inl he)
  have h0v : (0 : Space) ≠ v := fun h => hfan.2.2.2.1 (h ▸ hv)
  have : v ∈ affGe {0} ({v} ∩ e) := by rw [← h7]; exact ⟨self_mem_affGe h0v, hm⟩
  rw [singleton_inter_eq_empty.2 hve, affGe_empty] at this
  exact h0v (mem_singleton_iff.1 this).symm

/-- The cones over two edges without a common node meet only at `0`. -/
theorem cones_inter (hfan : FAN 0 V E) {e e' : Set Space} (he : e ∈ E) (he' : e' ∈ E)
    (hd : e ∩ e' = ∅) {p : Space} (h1 : p ∈ affGe {0} e) (h2 : p ∈ affGe {0} e') : p = 0 := by
  have h7 := hfan.2.2.2.2.2 e e' (Or.inl he) (Or.inl he')
  have : p ∈ affGe {0} (e ∩ e') := by rw [← h7]; exact ⟨h1, h2⟩
  rw [hd, affGe_empty] at this
  exact mem_singleton_iff.1 this

end

end Kepler.Sample
