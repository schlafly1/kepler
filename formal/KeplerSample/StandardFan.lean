/-
Sample port: the standard fan of a packing in the annulus.  Flyspeck `tame/tame_defs.hl`
(`ESTD`, `ECTC`, `surrounded_node`, `scriptL`, `contravening`), `tame/CKQOWSA.hl` (`CKQOWSA`)
and `tame/tame_general.hl` (`CONTRAVENING_FAN`, `CONTRAVENING_IMP_FULLY_SURROUNDED`).

`CKQOWSA`: for a packing `V` in the annulus `2 ≤ ‖v‖ ≤ 2.52`, the nodes `V` and the edges
`ESTD V` (pairs at distance at most `2.52`) are a fan.  The work is in the intersection property
`fan7`.  Flyspeck proves it from `LEMMA_3_POINTS_FINAL` and `LEMMA_4_POINTS_FINAL`
(`tame/CKQOWSA_3.hl`, `tame/CKQOWSA_4.hl`, 5,700 lines).  Here it comes from one identity
(`far_from_triangle`): a point at distance at least `2` from the three corners of a triangle with
sides at most `2.52` is at distance at least `√1.88` from every point of the triangle.  So a
segment of length at most `2.52` between two such points does not meet the triangle.

The last step of `contravening V ⟹ conforming (V, ESTD V)` is Flyspeck's `PIIJBJK` (a fully
surrounded fan is conforming).  It is proved in `FaceSolid.lean`, which has the theorems
`contravening_conforming` and `contravening_planar` without hypothesis.
-/
import KeplerSample.Connected
import KeplerSample.Packing
import KeplerSample.Local

namespace Kepler.Sample
open Set Function Real Metric

/-! ### Definitions -/

/-- `h0 = 1.26`. -/
noncomputable def h0 : ℝ := 1.26

/-- `lmfun h`. -/
noncomputable def lmfun (h : ℝ) : ℝ := if h ≤ h0 then (h0 - h) / (h0 - 1) else 0

/-- `ESTD V`, the standard edges. -/
def ESTD (V : Set Space) : Set (Set Space) :=
  {e | ∃ v w, v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w ≤ 2 * h0 ∧ e = {v, w}}

/-- `ECTC V`, the contact edges. -/
def ECTC (V : Set Space) : Set (Set Space) :=
  {e | ∃ v w, v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w = 2 ∧ e = {v, w}}

/-- `surrounded_node (V,E) v`. -/
def surroundedNode (V : Set Space) (E : Set (Set Space)) (v : Space) : Prop :=
  ∀ x ∈ dartOfFan V E, x.1 = v → azimDart V E x < π

/-- `scriptL V`. -/
noncomputable def scriptL (V : Set Space) : ℝ := ∑ᶠ v ∈ V, lmfun (‖v‖ / 2)

/-- `contravening V`. -/
def contravening (V : Set Space) : Prop :=
  Packing V ∧ V ⊆ ballAnnulus ∧ scriptL V > 12 ∧
    (∀ W, Packing W ∧ W ⊆ ballAnnulus → scriptL W ≤ scriptL V) ∧
    (V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15) ∧
    (∀ v ∈ V, surroundedNode V (ESTD V) v) ∧
    (∀ v ∈ V, surroundedNode V (ECTC V) v ∨ ‖v‖ = 2)

/-! ### A point far from the corners of a triangle is far from the triangle -/

theorem far_from_triangle {a c d q : Space} {μ1 μ2 : ℝ} (ha0 : 2 ≤ dist a 0)
    (hac : 2 ≤ dist a c) (had : 2 ≤ dist a d) (hc : dist c 0 ≤ 2.52) (hd : dist d 0 ≤ 2.52)
    (hcd : dist c d ≤ 2.52) (h1 : 0 ≤ μ1) (h2 : 0 ≤ μ2) (h12 : μ1 + μ2 ≤ 1)
    (hq : q = μ1 • c + μ2 • d) : 1.88 ≤ dist a q ^ 2 := by
  have e : dist a q ^ 2 = (1 - μ1 - μ2) * dist a 0 ^ 2 + μ1 * dist a c ^ 2 + μ2 * dist a d ^ 2 -
      ((1 - μ1 - μ2) * μ1 * dist c 0 ^ 2 + (1 - μ1 - μ2) * μ2 * dist d 0 ^ 2 +
        μ1 * μ2 * dist c d ^ 2) := by
    rw [hq]
    simp only [dist_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    ring
  obtain ⟨l0, hl0⟩ : ∃ l0, l0 = 1 - μ1 - μ2 := ⟨_, rfl⟩
  rw [← hl0] at e
  have hl : 0 ≤ l0 := by rw [hl0]; linarith
  have A0 : 4 ≤ dist a 0 ^ 2 := by nlinarith
  have A1 : 4 ≤ dist a c ^ 2 := by nlinarith
  have A2 : 4 ≤ dist a d ^ 2 := by nlinarith
  have C0 : dist c 0 ^ 2 ≤ 6.3504 := by nlinarith [dist_nonneg (x := c) (y := 0)]
  have C1 : dist d 0 ^ 2 ≤ 6.3504 := by nlinarith [dist_nonneg (x := d) (y := 0)]
  have C2 : dist c d ^ 2 ≤ 6.3504 := by nlinarith [dist_nonneg (x := c) (y := d)]
  have p0 := mul_le_mul_of_nonneg_left A0 hl
  have p1 := mul_le_mul_of_nonneg_left A1 h1
  have p2 := mul_le_mul_of_nonneg_left A2 h2
  have q0 := mul_le_mul_of_nonneg_left C0 (mul_nonneg hl h1)
  have q1 := mul_le_mul_of_nonneg_left C1 (mul_nonneg hl h2)
  have q2 := mul_le_mul_of_nonneg_left C2 (mul_nonneg h1 h2)
  have hs : l0 * μ1 + l0 * μ2 + μ1 * μ2 ≤ 1 / 3 := by
    have hsum : l0 + μ1 + μ2 = 1 := by rw [hl0]; ring
    nlinarith [sq_nonneg (l0 - μ1), sq_nonneg (l0 - μ2), sq_nonneg (μ1 - μ2)]
  have hsum : l0 + μ1 + μ2 = 1 := by rw [hl0]; ring
  rw [e]
  nlinarith

theorem through_segment {a b q : Space} {s t : ℝ} (hab : dist a b ≤ 2.52) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t = 1) (hq : q = s • a + t • b) (f1 : 1.88 ≤ dist a q ^ 2)
    (f2 : 1.88 ≤ dist b q ^ 2) : False := by
  have ht' : t = 1 - s := by linarith
  subst ht'
  have e1 : dist a q ^ 2 = (1 - s) ^ 2 * dist a b ^ 2 := by
    rw [hq]; simp only [dist_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : dist b q ^ 2 = s ^ 2 * dist a b ^ 2 := by
    rw [hq]; simp only [dist_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hL : dist a b ^ 2 ≤ 6.3504 := by nlinarith [dist_nonneg (x := a) (y := b)]
  rcases le_total s (1 / 2) with h | h
  · have h4 : s ^ 2 ≤ 1 / 4 := by nlinarith
    have := mul_le_mul h4 hL (sq_nonneg _) (by norm_num)
    rw [e2] at f2; linarith
  · have h4 : (1 - s) ^ 2 ≤ 1 / 4 := by nlinarith
    have := mul_le_mul h4 hL (sq_nonneg _) (by norm_num)
    rw [e1] at f1; linarith

/-! ### Points of a packing in the annulus -/

section
variable {V : Set Space}

theorem h0_eq : 2 * h0 = 2.52 := by unfold h0; norm_num

theorem annulus_bounds (hV : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) :
    2 ≤ dist v 0 ∧ dist v 0 ≤ 2.52 := by
  obtain ⟨h1, h2⟩ := hV hv
  rw [mem_closedBall] at h1
  rw [mem_ball, not_lt] at h2
  exact ⟨h2, by norm_num at h1 ⊢; linarith⟩

theorem zero_ne (hV : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) : (0 : Space) ≠ v := by
  intro h
  have := (annulus_bounds hV hv).1
  rw [← h, dist_self] at this
  norm_num at this

/-- A node in the cone over a pair of nodes at distance at most `2.52` is one of the two. -/
theorem node_in_cone (hV : V ⊆ ballAnnulus) (hP : Packing V) {x c d : Space} (hx : x ∈ V)
    (hc : c ∈ V) (hd : d ∈ V) (hcd : dist c d ≤ 2.52) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (h : x = γ • c + δ • d) : x = c ∨ x = d := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨x1, x2⟩ := annulus_bounds hV hx
  obtain ⟨c1, c2⟩ := annulus_bounds hV hc
  obtain ⟨d1, d2⟩ := annulus_bounds hV hd
  have hxc := hP x hx c hc hne.1
  have hxd := hP x hx d hd hne.2
  by_cases hs : γ + δ ≤ 1
  · have := far_from_triangle x1 hxc hxd c2 d2 hcd hγ hδ hs h
    rw [dist_self] at this
    norm_num at this
  · have hS : 0 < γ + δ := by linarith
    have hq : (γ / (γ + δ)) • c + (δ / (γ + δ)) • d = (1 / (γ + δ)) • x + (0 : ℝ) • x := by
      rw [h, zero_smul, add_zero, smul_add, smul_smul, smul_smul, one_div, ← div_eq_inv_mul,
        ← div_eq_inv_mul]
    have hμ : 1 / (γ + δ) + 0 ≤ 1 := by rw [add_zero, div_le_one hS]; linarith
    have hxx : dist x x ≤ 2.52 := by rw [dist_self]; norm_num
    have hcx : 2 ≤ dist c x := by rw [dist_comm]; exact hxc
    have hdx : 2 ≤ dist d x := by rw [dist_comm]; exact hxd
    have f1 := far_from_triangle c1 hcx hcx x2 x2 hxx (div_pos one_pos hS).le le_rfl hμ hq
    have f2 := far_from_triangle d1 hdx hdx x2 x2 hxx (div_pos one_pos hS).le le_rfl hμ hq
    exact through_segment hcd (div_nonneg hγ hS.le) (div_nonneg hδ hS.le)
      (by rw [← add_div, div_self hS.ne']) rfl f1 f2

theorem cross_aux (hV : V ⊆ ballAnnulus) (hP : Packing V) {a b c d : Space} (ha : a ∈ V)
    (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (hab : dist a b ≤ 2.52) (hcd : dist c d ≤ 2.52)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {α β γ δ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hS : 0 < α + β) (hle : γ + δ ≤ α + β)
    (h : α • a + β • b = γ • c + δ • d) : False := by
  have e1 : ∀ (x y : Space) (s t : ℝ),
      (s / (α + β)) • x + (t / (α + β)) • y = (α + β)⁻¹ • (s • x + t • y) := fun x y s t => by
    rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have hq : (α / (α + β)) • a + (β / (α + β)) • b =
      (γ / (α + β)) • c + (δ / (α + β)) • d := by rw [e1, e1, h]
  have hμ : γ / (α + β) + δ / (α + β) ≤ 1 := by rw [← add_div, div_le_one hS]; exact hle
  obtain ⟨c1, c2⟩ := annulus_bounds hV hc
  obtain ⟨d1, d2⟩ := annulus_bounds hV hd
  have f1 := far_from_triangle (annulus_bounds hV ha).1 (hP a ha c hc hac) (hP a ha d hd had)
    c2 d2 hcd (div_nonneg hγ hS.le) (div_nonneg hδ hS.le) hμ hq
  have f2 := far_from_triangle (annulus_bounds hV hb).1 (hP b hb c hc hbc) (hP b hb d hd hbd)
    c2 d2 hcd (div_nonneg hγ hS.le) (div_nonneg hδ hS.le) hμ hq
  exact through_segment hab (div_nonneg hα hS.le) (div_nonneg hβ hS.le)
    (by rw [← add_div, div_self hS.ne']) rfl f1 f2

/-- The cones over two pairs of nodes without a common node meet only at `0`. -/
theorem cones_cross (hV : V ⊆ ballAnnulus) (hP : Packing V) {a b c d : Space} (ha : a ∈ V)
    (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (hab : dist a b ≤ 2.52) (hcd : dist c d ≤ 2.52)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {α β γ δ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (h : α • a + β • b = γ • c + δ • d) :
    α + β = 0 := by
  by_contra hne
  have hS : 0 < α + β := lt_of_le_of_ne (add_nonneg hα hβ) (Ne.symm hne)
  rcases le_total (γ + δ) (α + β) with hle | hle
  · exact cross_aux hV hP ha hb hc hd hab hcd hac had hbc hbd hα hβ hγ hδ hS hle h
  · exact cross_aux hV hP hc hd ha hb hcd hab hac.symm hbc.symm had.symm hbd.symm hγ hδ hα hβ
      (lt_of_lt_of_le hS hle) hle h.symm

/-! ### Cones -/

theorem mem_affGe_single {a : Space} (h : (0 : Space) ≠ a) {t : ℝ} (ht : 0 ≤ t) :
    t • a ∈ affGe {0} {a} := by
  classical
  refine ⟨fun y => if y = a then t else 1 - t, ?_, ?_, ?_⟩
  · rw [singleton_union, finsum_mem_pair h]; simp [h]
  · intro w hw; rw [mem_singleton_iff.1 hw]; simpa using ht
  · rw [singleton_union, finsum_mem_pair h]; simp [h]

/-- The cone over a pair, also when the two points are equal. -/
theorem cone_pair_iff {a b p : Space} (h0a : (0 : Space) ≠ a) (h0b : (0 : Space) ≠ b) :
    p ∈ affGe {0} {a, b} ↔ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ p = α • a + β • b := by
  by_cases hab : a = b
  · rw [← hab, pair_eq_singleton]
    constructor
    · intro hp
      obtain ⟨s1, s2, h2, -, rfl⟩ := mem_affGe_1_1 h0a hp
      exact ⟨s2, 0, h2, le_rfl, by simp⟩
    · rintro ⟨α, β, hα, hβ, rfl⟩
      rw [← add_smul]
      exact mem_affGe_single h0a (add_nonneg hα hβ)
  · exact affGe_pair_iff h0a h0b hab

theorem affGe_mono {S T : Set Space} (h0 : (0 : Space) ∉ T) (h : S ⊆ T) :
    affGe {(0 : Space)} S ⊆ affGe {0} T := by
  classical
  rintro p ⟨f, rfl, hs, h1⟩
  have hsub : ({0} ∪ S : Set Space) ⊆ {0} ∪ T := union_subset_union_right _ h
  have key : ∀ {M : Type} [AddCommMonoid M] (F : Space → M),
      (∀ w, w ∉ ({0} ∪ S : Set Space) → F w = 0) →
      ∑ᶠ w ∈ ({0} ∪ T : Set Space), F w = ∑ᶠ w ∈ ({0} ∪ S : Set Space), F w := by
    intro M _ F hF
    apply finsum_mem_inter_support_eq
    ext w
    constructor
    · rintro ⟨-, hw⟩
      refine ⟨?_, hw⟩
      by_contra hn
      exact hw (hF w hn)
    · rintro ⟨hw1, hw⟩
      exact ⟨hsub hw1, hw⟩
  refine ⟨fun w => if w ∈ ({0} ∪ S : Set Space) then f w else 0, ?_, ?_, ?_⟩
  · rw [key (fun w => (if w ∈ ({0} ∪ S : Set Space) then f w else 0) • w)
      (fun w hw => by beta_reduce; rw [if_neg hw, zero_smul])]
    exact finsum_mem_congr rfl fun w hw => by beta_reduce; rw [if_pos hw]
  · intro w hw
    by_cases hw' : w ∈ ({0} ∪ S : Set Space)
    · simp only [hw', ↓reduceIte]
      rcases hw' with hw0 | hwS
      · rw [mem_singleton_iff.1 hw0] at hw; exact absurd hw h0
      · exact hs w hwS
    · simp only [hw', ↓reduceIte, le_refl]
  · rw [key (fun w => if w ∈ ({0} ∪ S : Set Space) then f w else 0) (fun w hw => by beta_reduce; rw [if_neg hw]),
      ← h1]
    exact finsum_mem_congr rfl fun w hw => by beta_reduce; rw [if_pos hw]

theorem collinear_zero {v q : Space} (hcol : Collinear ℝ {0, v, q}) (hv0 : v ≠ 0) :
    ∃ c : ℝ, q = c • v := by
  obtain ⟨dir, hdir⟩ := (collinear_iff_of_mem (p₀ := (0 : Space)) (by simp)).1 hcol
  obtain ⟨r1, hr1⟩ := hdir v (by simp)
  obtain ⟨r2, hr2⟩ := hdir q (by simp)
  simp only [vadd_eq_add, add_zero] at hr1 hr2
  have hr1ne : r1 ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hr1
    exact hv0 hr1
  refine ⟨r2 / r1, ?_⟩
  rw [hr2]
  conv_rhs => rw [hr1]
  rw [smul_smul, div_mul_cancel₀ _ hr1ne]

/-- The cones over two pairs with a common node. -/
theorem share (hV : V ⊆ ballAnnulus) (hP : Packing V) {x y z : Space} (hx : x ∈ V) (hy : y ∈ V)
    (hz : z ∈ V) (hxy : dist x y ≤ 2.52) (hxz : dist x z ≤ 2.52) {α β γ δ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) {p : Space} (h1 : p = α • x + β • y)
    (h2 : p = γ • x + δ • z) : p ∈ affGe {0} (({x, y} : Set Space) ∩ {x, z}) := by
  have h0x := zero_ne hV hx
  by_cases hyz : y = z
  · rw [hyz, inter_self]
    exact (cone_pair_iff h0x (zero_ne hV hz)).2 ⟨γ, δ, hγ, hδ, h2⟩
  have hray : ∀ t : ℝ, 0 ≤ t → p = t • x → p ∈ affGe {0} (({x, y} : Set Space) ∩ {x, z}) := by
    intro t ht e
    rw [e]
    refine affGe_mono ?_ (singleton_subset_iff.2
      (⟨by simp, by simp⟩ : x ∈ ({x, y} : Set Space) ∩ {x, z})) (mem_affGe_single h0x ht)
    rintro ⟨h | h, -⟩
    · exact h0x h
    · exact zero_ne hV hy h
  by_cases hyx : y = x
  · exact hray (α + β) (add_nonneg hα hβ) (by rw [h1, hyx, add_smul])
  by_cases hzx : z = x
  · exact hray (γ + δ) (add_nonneg hγ hδ) (by rw [h2, hzx, add_smul])
  by_cases hβ0 : β = 0
  · exact hray α hα (by rw [h1, hβ0, zero_smul, add_zero])
  by_cases hδ0 : δ = 0
  · exact hray γ hγ (by rw [h2, hδ0, zero_smul, add_zero])
  exfalso
  have h : α • x + β • y = γ • x + δ • z := h1.symm.trans h2
  rcases le_total α γ with hle | hle
  · have e : y = (δ / β) • z + ((γ - α) / β) • x := by
      have e0 : β • y = γ • x + δ • z - α • x := eq_sub_of_add_eq' h
      calc y = β⁻¹ • (β • y) := by rw [smul_smul, inv_mul_cancel₀ hβ0, one_smul]
        _ = _ := by
          rw [e0, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, div_eq_inv_mul,
            div_eq_inv_mul, mul_sub, sub_smul]
          abel
    rcases node_in_cone hV hP hy hz hx (by rw [dist_comm]; exact hxz) (div_nonneg hδ hβ)
      (div_nonneg (sub_nonneg.2 hle) hβ) e with h' | h'
    · exact hyz h'
    · exact hyx h'
  · have e : z = (β / δ) • y + ((α - γ) / δ) • x := by
      have e0 : δ • z = α • x + β • y - γ • x := eq_sub_of_add_eq' h.symm
      calc z = δ⁻¹ • (δ • z) := by rw [smul_smul, inv_mul_cancel₀ hδ0, one_smul]
        _ = _ := by
          rw [e0, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, div_eq_inv_mul,
            div_eq_inv_mul, mul_sub, sub_smul]
          abel
    rcases node_in_cone hV hP hz hy hx (by rw [dist_comm]; exact hxy) (div_nonneg hβ hδ)
      (div_nonneg (sub_nonneg.2 hle) hδ) e with h' | h'
    · exact hyz h'.symm
    · exact hzx h'

theorem cones_inter_subset (hV : V ⊆ ballAnnulus) (hP : Packing V) {a b c d : Space}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (hab : dist a b ≤ 2.52)
    (hcd : dist c d ≤ 2.52) :
    affGe {0} {a, b} ∩ affGe {0} {c, d} ⊆ affGe {0} (({a, b} : Set Space) ∩ {c, d}) := by
  rintro p ⟨hp1, hp2⟩
  obtain ⟨α, β, hα, hβ, e1⟩ := (cone_pair_iff (zero_ne hV ha) (zero_ne hV hb)).1 hp1
  obtain ⟨γ, δ, hγ, hδ, e2⟩ := (cone_pair_iff (zero_ne hV hc) (zero_ne hV hd)).1 hp2
  have hba : dist b a ≤ 2.52 := by rw [dist_comm]; exact hab
  have e1' : p = β • b + α • a := by rw [e1, add_comm]
  by_cases h1 : a = c
  · rw [← h1] at hcd e2 ⊢
    exact share hV hP ha hb hd hab hcd hα hβ hγ hδ e1 e2
  by_cases h2 : a = d
  · rw [← h2] at hcd e2 ⊢
    rw [pair_comm c a]
    exact share hV hP ha hb hc hab (by rw [dist_comm]; exact hcd) hα hβ hδ hγ e1
      (by rw [e2, add_comm])
  by_cases h3 : b = c
  · rw [← h3] at hcd e2 ⊢
    rw [pair_comm a b]
    exact share hV hP hb ha hd hba hcd hβ hα hγ hδ e1' e2
  by_cases h4 : b = d
  · rw [← h4] at hcd e2 ⊢
    rw [pair_comm a b, pair_comm c b]
    exact share hV hP hb ha hc hba (by rw [dist_comm]; exact hcd) hβ hα hδ hγ e1'
      (by rw [e2, add_comm])
  · have hsum := cones_cross hV hP ha hb hc hd hab hcd h1 h2 h3 h4 hα hβ hγ hδ (e1.symm.trans e2)
    have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have hp0 : p = 0 := by rw [e1, hα0, hβ0, zero_smul, zero_smul, add_zero]
    refine affGe_mono ?_ (empty_subset _) (by rw [affGe_empty, hp0]; rfl)
    rintro ⟨h | h, -⟩
    · exact zero_ne hV ha h
    · exact zero_ne hV hb h

theorem estd_not_collinear (hV : V ⊆ ballAnnulus) (hP : Packing V) {v w : Space} (hv : v ∈ V)
    (hw : w ∈ V) (hne : v ≠ w) (hd : dist v w ≤ 2.52) : ¬ Collinear ℝ {0, v, w} := by
  intro hcol
  obtain ⟨c, hc⟩ := collinear_zero hcol (zero_ne hV hv).symm
  rcases le_or_gt 0 c with h | h
  · rcases node_in_cone hV hP hw hv hv (by rw [dist_self]; norm_num) h le_rfl
      (by rw [zero_smul, add_zero]; exact hc) with h' | h' <;> exact hne h'.symm
  · have e1 : dist v w = (1 - c) * ‖v‖ := by
      rw [dist_eq_norm, hc, show v - c • v = (1 - c) • v by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (by linarith)]
    have e2 : ‖w‖ = -c * ‖v‖ := by rw [hc, norm_smul, Real.norm_of_nonpos h.le]
    have b1 := (annulus_bounds hV hv).1
    have b2 := (annulus_bounds hV hw).1
    rw [dist_zero_right] at b1 b2
    linarith

/-! ### The standard fan -/

theorem gen_edge {e : Set Space} (he : e ∈ ESTD V ∪ {s | ∃ v ∈ V, s = {v}}) :
    ∃ a b, a ∈ V ∧ b ∈ V ∧ dist a b ≤ 2.52 ∧ e = {a, b} := by
  rcases he with ⟨v, w, hv, hw, -, hd, rfl⟩ | ⟨v, hv, rfl⟩
  · exact ⟨v, w, hv, hw, by rw [← h0_eq]; exact hd, rfl⟩
  · exact ⟨v, v, hv, hv, by rw [dist_self]; norm_num, (pair_eq_singleton v).symm⟩

/-- `CKQOWSA`: the standard fan of a packing in the annulus is a fan. -/
theorem CKQOWSA (hV : V ⊆ ballAnnulus) (hP : Packing V) (hne : V.Nonempty) :
    FAN 0 V (ESTD V) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro x ⟨e, ⟨v, w, hv, hw, -, -, rfl⟩, hx⟩
    rcases hx with h | h
    · rw [h]; exact hv
    · rw [mem_singleton_iff.1 h]; exact hw
  · rintro e ⟨v, w, -, -, hvw, -, rfl⟩
    exact ⟨toFinite _, ncard_pair hvw⟩
  · refine (KIUMVTC 0 4 hP).subset fun v hv => ⟨hv, ?_⟩
    rw [mem_ball]
    have := (annulus_bounds hV hv).2
    norm_num at this ⊢
    linarith
  · exact fun h => h hne.some_mem
  · exact fun h => zero_ne hV h rfl
  · rintro e ⟨v, w, hv, hw, hvw, hd, rfl⟩
    rw [singleton_union]
    exact estd_not_collinear hV hP hv hw hvw (by rw [← h0_eq]; exact hd)
  · intro e1 e2 h1 h2
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := gen_edge h1
    obtain ⟨c, d, hc, hd, hcd, rfl⟩ := gen_edge h2
    apply Subset.antisymm (cones_inter_subset hV hP ha hb hc hd hab hcd)
    intro p hp
    refine ⟨affGe_mono ?_ inter_subset_left hp, affGe_mono ?_ inter_subset_right hp⟩
    · rintro (h | h)
      · exact zero_ne hV ha h
      · exact zero_ne hV hb h
    · rintro (h | h)
      · exact zero_ne hV hc h
      · exact zero_ne hV hd h

/-- `CONTRAVENING_FAN`. -/
theorem CONTRAVENING_FAN (h : contravening V) : FAN 0 V (ESTD V) := by
  obtain ⟨hP, hV, -, -, hcard, -, -⟩ := h
  refine CKQOWSA hV hP (nonempty_of_ncard_ne_zero ?_)
  rcases hcard with h | h | h <;> rw [h] <;> norm_num

/-- `CONTRAVENING_IMP_FULLY_SURROUNDED`. -/
theorem CONTRAVENING_IMP_FULLY_SURROUNDED (h : contravening V) : fullySurrounded V (ESTD V) := by
  intro p hp
  have hpV : p.1 ∈ V := by
    rcases hp with ⟨-, hv, -⟩ | hp
    · exact hv
    · obtain ⟨v, w, hv, hw, -, -, e⟩ := hp
      have : p.1 ∈ ({v, w} : Set Space) := by rw [← e]; simp
      rcases this with h' | h'
      · rw [h']; exact hv
      · rw [mem_singleton_iff.1 h']; exact hw
  exact h.2.2.2.2.2.1 p.1 hpV p hp rfl

/-- The standard fan of a contravening packing is conforming, given Flyspeck's `PIIJBJK`
(a fully surrounded fan is conforming) for this fan. -/
theorem contravening_conforming_of (h : contravening V)
    (hPIIJBJK : FAN 0 V (ESTD V) → fullySurrounded V (ESTD V) → conforming V (ESTD V)) :
    conforming V (ESTD V) :=
  hPIIJBJK (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h)

/-- `JGTDEBU1`, with the same hypothesis: the hypermap of the standard fan is planar. -/
theorem contravening_planar_of (h : contravening V)
    (hPIIJBJK : FAN 0 V (ESTD V) → fullySurrounded V (ESTD V) → conforming V (ESTD V)) :
    (hypermapOfFan V (ESTD V)).Planar :=
  GGRLKHP (CONTRAVENING_FAN h) (contravening_conforming_of h hPIIJBJK)

end

end Kepler.Sample
