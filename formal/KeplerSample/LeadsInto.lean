/-
Sample port, sixth part: towards Flyspeck's `GGRLKHP`.  Each face of the hypermap of a fully
surrounded fan leads into a topological component of the complement of the fan.

* `leads_exists`: the region `rw_dart_fan` at a dart, for a cone narrow enough, is convex and
  does not meet the fan, so it is in one topological component;
* `leads_face`: the regions at a dart `(v,u)` and at the next dart `(u,t)` of its face are in the
  same component: a thin convex slab on one side of the cone over `v, u` (`slab`) meets both and
  does not meet the fan (`exists_slab`);
* `face_leads`: so `dartset_leads_into` of a face is a topological component;
* `planar_of_conforming_of_connected`: a conforming fan has a planar hypermap, given that the
  hypermap is connected (`WGVWSKE`).

Flyspeck's proofs of these facts are in `fan/topology.hl` and `fan/planarity.hl`; the proofs
here are direct.
-/
import KeplerSample.Cones

namespace Kepler.Sample
open Set Function Real Metric

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring))

/-! ### Small lemmas -/

theorem pos_combo {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 0 < a * p + b * q := by
  rcases ha.lt_or_eq with h | h
  · have := mul_pos h hp
    have := mul_nonneg hb hq.le
    linarith
  · have hb1 : b = 1 := by linarith
    rw [← h, hb1]; linarith

theorem lin_pos {c γ T X δ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hγc : γ < δ * c)
    (hδ : δ * (|X| + 1) ≤ T) : 0 < c * T + γ * X := by
  have h1 : -(γ * |X|) ≤ γ * X := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le X) hγ.le
    linarith
  have h2 : γ * (|X| + 1) < δ * c * (|X| + 1) :=
    mul_lt_mul_of_pos_right hγc (by positivity)
  have h3 : c * (δ * (|X| + 1)) ≤ c * T := mul_le_mul_of_nonneg_left hδ hc.le
  nlinarith

theorem exists_common_upper {ι : Type*} {S : Set ι} (hS : S.Finite) (P : ι → ℝ → Prop)
    (hmono : ∀ i a b, a ≤ b → P i a → P i b) (h : ∀ i ∈ S, ∃ a, 0 ≤ a ∧ a < 1 ∧ P i a) :
    ∃ a, 0 ≤ a ∧ a < 1 ∧ ∀ i ∈ S, P i a := by
  classical
  have key : ∀ F : Finset ι, (∀ i ∈ F, i ∈ S) → ∃ a, 0 ≤ a ∧ a < 1 ∧ ∀ i ∈ F, P i a := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; exact ⟨0, le_rfl, one_pos, by simp⟩
    | insert i F _ ih =>
      intro hF
      obtain ⟨a, ha0, ha1, haF⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
      obtain ⟨b, hb0, hb1, hb⟩ := h i (hF i (Finset.mem_insert_self _ _))
      refine ⟨max a b, le_max_of_le_left ha0, max_lt ha1 hb1, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with hj | hj
      · rw [hj]; exact hmono _ _ _ (le_max_right _ _) hb
      · exact hmono _ _ _ (le_max_left _ _) (haF j hj)
  obtain ⟨a, h0, h1, ha⟩ := key hS.toFinset fun i hi => hS.mem_toFinset.1 hi
  exact ⟨a, h0, h1, fun i hi => ha i (hS.mem_toFinset.2 hi)⟩

theorem exists_common_lower {ι : Type*} {S : Set ι} (hS : S.Finite) (P : ι → ℝ → Prop)
    (hmono : ∀ i a b, a ≤ b → P i b → P i a) (h : ∀ i ∈ S, ∃ a, 0 < a ∧ P i a) :
    ∃ a, 0 < a ∧ ∀ i ∈ S, P i a := by
  classical
  have key : ∀ F : Finset ι, (∀ i ∈ F, i ∈ S) → ∃ a, 0 < a ∧ ∀ i ∈ F, P i a := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, by simp⟩
    | insert i F _ ih =>
      intro hF
      obtain ⟨a, ha0, haF⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
      obtain ⟨b, hb0, hb⟩ := h i (hF i (Finset.mem_insert_self _ _))
      refine ⟨min a b, lt_min ha0 hb0, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with hj | hj
      · rw [hj]; exact hmono _ _ _ (min_le_right _ _) hb
      · exact hmono _ _ _ (min_le_left _ _) (haF j hj)
  obtain ⟨a, h0, ha⟩ := key hS.toFinset fun i hi => hS.mem_toFinset.1 hi
  exact ⟨a, h0, fun i hi => ha i (hS.mem_toFinset.2 hi)⟩

theorem lin_indep_pair {a b : Space} (h : ¬ Collinear ℝ {0, a, b}) {α β : ℝ}
    (hq : α • a + β • b = 0) : α = 0 ∧ β = 0 := by
  have hb0 : (0 : Space) ≠ b := ne_of_not_collinear' h
  have key : α = 0 := by
    by_contra hα
    apply h
    have h1 : α • a = -(β • b) := eq_neg_of_add_eq_zero_left hq
    have : a - 0 = (α⁻¹ * -β) • (b - 0) := by
      rw [sub_zero, sub_zero, mul_smul, neg_smul, ← h1, smul_smul, inv_mul_cancel₀ hα, one_smul]
    have hc := collinear_of_sub_eq_smul this
    rwa [pair_comm b a] at hc
  refine ⟨key, ?_⟩
  rw [key, zero_smul, zero_add] at hq
  rcases smul_eq_zero.1 hq with h' | h'
  · exact h'
  · exact absurd h'.symm hb0

/-! ### Convex and open sets -/

theorem convex_triple_right (v u : Space) : Convex ℝ {y | 0 < triple v u y} := by
  intro x hx y hy a b ha hb hab
  show 0 < triple v u (a • x + b • y)
  rw [show triple v u (a • x + b • y) = a * triple v u x + b * triple v u y by tr]
  exact pos_combo hx hy ha hb hab

theorem convex_triple_mid (v w : Space) : Convex ℝ {y | 0 < triple v y w} := by
  intro x hx y hy a b ha hb hab
  show 0 < triple v (a • x + b • y) w
  rw [show triple v (a • x + b • y) w = a * triple v x w + b * triple v y w by tr]
  exact pos_combo hx hy ha hb hab

theorem mem_rcone {v y : Space} {h : ℝ} : y ∈ rconeFan 0 v h ↔ ‖y‖ * ‖v‖ * h < inner ℝ y v := by
  show dist y 0 * dist v 0 * h < inner ℝ (y - 0) (v - 0) ↔ _
  rw [sub_zero, sub_zero, dist_zero_right, dist_zero_right]

theorem rcone_mono {v y : Space} {a b : ℝ} (hab : a ≤ b) (h : y ∈ rconeFan 0 v b) :
    y ∈ rconeFan 0 v a := by
  rw [mem_rcone] at h ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hab (by positivity)) h

theorem convex_rcone {v : Space} {h : ℝ} (hh : 0 ≤ h) : Convex ℝ (rconeFan 0 v h) := by
  intro x hx y hy a b ha hb hab
  rw [mem_rcone] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hn : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 : ‖a • x + b • y‖ * ‖v‖ * h ≤ (a * ‖x‖ + b * ‖y‖) * ‖v‖ * h := by gcongr
  have h2 := pos_combo (sub_pos.2 hx) (sub_pos.2 hy) ha hb hab
  nlinarith

theorem isOpen_rcone (v : Space) (h : ℝ) : IsOpen (rconeFan 0 v h) := by
  have : rconeFan 0 v h = {y | ‖y‖ * ‖v‖ * h < inner ℝ y v} := by
    ext y; exact mem_rcone
  rw [this]
  exact isOpen_lt (by fun_prop) (by fun_prop)

theorem self_mem_rcone {v : Space} (hv : v ≠ 0) {h : ℝ} (hh : h < 1) : v ∈ rconeFan 0 v h := by
  rw [mem_rcone, real_inner_self_eq_norm_sq]
  have := norm_pos_iff.2 hv
  nlinarith [mul_pos this this]

theorem near_point {U : Set Space} (hU : IsOpen U) {p : Space} (hp : p ∈ U) (q : Space) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ p + τ • q ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p hp
  have hpos : 0 < ε / (2 * (‖q‖ + 1)) := by positivity
  refine ⟨min 1 (ε / (2 * (‖q‖ + 1))), lt_min one_pos hpos, min_le_left _ _, hball ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (le_min zero_le_one hpos.le)]
  calc min 1 (ε / (2 * (‖q‖ + 1))) * ‖q‖ ≤ ε / (2 * (‖q‖ + 1)) * ‖q‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg q)
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [mul_nonneg hε.le (norm_nonneg q)]

/-! ### The slab along an edge -/

/-- A thin slab on one side of the cone over `v, u`. -/
def slab (v u : Space) (δ : ℝ) : Set Space :=
  {y | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ γ < δ * α ∧ γ < δ * β ∧
    y = α • v + β • u + γ • cross v u}

theorem convex_slab (v u : Space) (δ : ℝ) : Convex ℝ (slab v u δ) := by
  rintro y1 ⟨α1, β1, γ1, a1, b1, c1, d1, e1, rfl⟩ y2 ⟨α2, β2, γ2, a2, b2, c2, d2, e2, rfl⟩
    a b ha hb hab
  refine ⟨a * α1 + b * α2, a * β1 + b * β2, a * γ1 + b * γ2, pos_combo a1 a2 ha hb hab,
    pos_combo b1 b2 ha hb hab, pos_combo c1 c2 ha hb hab, ?_, ?_, by module⟩
  · have := pos_combo (sub_pos.2 d1) (sub_pos.2 d2) ha hb hab
    nlinarith
  · have := pos_combo (sub_pos.2 e1) (sub_pos.2 e2) ha hb hab
    nlinarith

theorem slab_far {v u : Space} {δ η : ℝ} {C : Set Space} (hη0 : 0 < η)
    (hη : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → ∀ z ∈ C, η * (α + β) ≤ dist (α • v + β • u) z)
    (hδ : δ * ‖cross v u‖ ≤ η) {y : Space} (hy : y ∈ slab v u δ) : y ∉ C := by
  obtain ⟨α, β, γ, hα, hβ, hγ, h1, h2, rfl⟩ := hy
  intro hm
  have := hη α β hα.le hβ.le _ hm
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le] at this
  have h3 := mul_le_mul_of_nonneg_right h1.le (norm_nonneg (cross v u))
  have h4 := mul_le_mul_of_nonneg_left hδ hα.le
  have h5 := mul_pos hη0 hβ
  nlinarith

theorem slab_point (v u : Space) {δ : ℝ} (hδ : 0 < δ) :
    (∀ e : ℝ, e < 1 → v ≠ 0 → ∃ y ∈ slab v u δ, y ∈ rconeFan 0 v e) ∧
      (∀ e : ℝ, e < 1 → u ≠ 0 → ∃ y ∈ slab v u δ, y ∈ rconeFan 0 u e) := by
  constructor
  · intro e he hv
    obtain ⟨τ, h0, h1, hm⟩ := near_point (isOpen_rcone v e) (self_mem_rcone hv he)
      (u + (δ / 2) • cross v u)
    refine ⟨_, ⟨1, τ, τ * (δ / 2), one_pos, h0, by positivity, by nlinarith, by nlinarith, ?_⟩, hm⟩
    module
  · intro e he hu
    obtain ⟨τ, h0, h1, hm⟩ := near_point (isOpen_rcone u e) (self_mem_rcone hu he)
      (v + (δ / 2) • cross v u)
    refine ⟨_, ⟨τ, 1, τ * (δ / 2), h0, one_pos, by positivity, by nlinarith, by nlinarith, ?_⟩, hm⟩
    module

/-! ### The geometry at a dart -/

section
variable {V : Set Space} {E : Set (Set Space)}

/-- The wedge at a dart of a fully surrounded fan, by triple products. -/
theorem dart_geom (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v u : Space}
    (hd : (v, u) ∈ dartsOfHyp E V) :
    ∃ w, azimCycle (EE v E) 0 v u = w ∧ u ∈ EE v E ∧ 0 < triple v u w ∧
      wDartFan 0 V E v u = {y | 0 < triple v u y ∧ 0 < triple v y w} ∧
      ∀ r ∈ EE v E, ¬(0 < triple v u r ∧ 0 < triple v r w) := by
  obtain ⟨hu, hns, hazim, -⟩ := dart_facts hfan hfs hd
  have hW := fan_cyclicAt hfan v
  obtain ⟨s1, s2, s3⟩ := azimCycle_spec hW hu hns
  obtain ⟨hWfin, hcol, hinj⟩ := hW
  have hlt : azimDart V E (v, u) < π := hfs _ (by rw [dartOfFan_eq hfan]; exact hd)
  rw [hazim] at hlt
  have cu := hcol u hu
  have cw := hcol _ s2
  have hpos : 0 < azim 0 v u (azimCycle (EE v E) 0 v u) :=
    lt_of_le_of_ne (azim_nonneg _ _ _ _) fun h => s1 (hinj u hu _ s2 h.symm).symm
  have hwedge : ∀ y, y ∈ wedge 0 v u (azimCycle (EE v E) 0 v u) ↔
      0 < triple v u y ∧ 0 < triple v y (azimCycle (EE v E) 0 v u) :=
    fun y => mem_wedge_iff cu cw hlt
  refine ⟨_, rfl, hu, triple_pos_of_azim cu cw hpos hlt, ?_, ?_⟩
  · have hc : 1 < (setOfEdge v V E).ncard := by
      rw [setOfEdge_eq hfan]
      exact (one_lt_ncard_iff hWfin).2 ⟨u, _, hu, s2, s1.symm⟩
    unfold wDartFan
    simp only [hc, ↓reduceIte]
    rw [sigmaFan_eq hfan hu]
    ext y; exact hwedge y
  · intro r hr hrr
    obtain ⟨-, h1, h2⟩ := (hwedge r).2 hrr
    by_cases hru : r = u
    · rw [hru, azim_self cu] at h1; exact lt_irrefl _ h1
    · exact absurd (s3 r hr hru) (not_le.2 h2)

/-- The next dart of the face. -/
theorem ff_dart (hfan : FAN 0 V E) {v u : Space} (ho : {v, u} ∈ E) :
    ∃ t, ffOfHyp 0 V E (v, u) = (u, t) ∧ t ∈ EE u E ∧ azimCycle (EE u E) 0 u t = v := by
  have hvu : v ∈ EE u E := by show {u, v} ∈ E; rw [pair_comm]; exact ho
  obtain ⟨y, hy, hyv⟩ := (BIJ_AZIM_CYCLE_EE hfan u).surjOn hvu
  have hs := Classical.epsilon_spec
    (p := fun y => y ∈ EE u E ∧ azimCycle (EE u E) 0 u y = v) ⟨y, hy, hyv⟩
  exact ⟨_, ff_ord ho, hs.1, hs.2⟩

/-- The cone over an edge at `v` does not meet the wedge at a dart at `v`. -/
theorem cone_at_node (hfan : FAN 0 V E) {v u w : Space}
    (hmin : ∀ r ∈ EE v E, ¬(0 < triple v u r ∧ 0 < triple v r w)) {e : Set Space} (he : e ∈ E)
    (hve : v ∈ e) {y : Space} (hy : y ∈ affGe {0} e) :
    ¬(0 < triple v u y ∧ 0 < triple v y w) := by
  have main : ∀ (r : Space) (c1 c2 : ℝ), r ∈ EE v E → 0 ≤ c2 →
      ¬(0 < triple v u (c1 • v + c2 • r) ∧ 0 < triple v (c1 • v + c2 • r) w) := by
    rintro r c1 c2 hr hc ⟨h1, h2⟩
    rw [show triple v u (c1 • v + c2 • r) = c2 * triple v u r by tr] at h1
    rw [show triple v (c1 • v + c2 • r) w = c2 * triple v r w by tr] at h2
    have hc2 : 0 < c2 := by
      rcases hc.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at h1; exact absurd h1 (lt_irrefl _)
    exact hmin r hr ⟨(pos_iff_pos_of_mul_pos h1).1 hc2, (pos_iff_pos_of_mul_pos h2).1 hc2⟩
  obtain ⟨a, b, rfl, -, -, h0a, h0b, hab, -⟩ := edge_pair hfan he
  obtain ⟨α, β, hα, hβ, rfl⟩ := (affGe_pair_iff h0a h0b hab).1 hy
  rcases hve with hva | hvb
  · rw [← hva] at he ⊢
    exact main b α β he hβ
  · have hvb' : v = b := hvb
    rw [← hvb'] at he ⊢
    rw [add_comm]
    exact main a β α (by show {v, a} ∈ E; rw [pair_comm]; exact he) hα

/-- The region at a dart, for a narrow cone, does not meet the fan. -/
theorem rw_subset_yfan (hfan : FAN 0 V E) {v u w : Space} (hvV : v ∈ V)
    (hW : wDartFan 0 V E v u = {y | 0 < triple v u y ∧ 0 < triple v y w})
    (hmin : ∀ r ∈ EE v E, ¬(0 < triple v u r ∧ 0 < triple v r w)) :
    ∃ eps : ℝ, 0 ≤ eps ∧ eps < 1 ∧ rwDartFan 0 V E v u eps ⊆ yfan 0 E := by
  obtain ⟨eps, h0, h1, heps⟩ := exists_common_upper
    ((finite_edges hfan).subset (sep_subset E fun e => v ∉ e))
    (fun e eps => ∀ y ∈ affGe {0} e, y ∉ rconeFan 0 v eps)
    (fun e a b hab h y hy hyb => h y hy (rcone_mono hab hyb))
    (fun e he => cone_avoid_rcone (edge_cone hfan he.1) (node_notMem_cone hfan hvV he.1 he.2))
  refine ⟨eps, h0, h1, ?_⟩
  rintro y ⟨hyW, hyr⟩
  refine ⟨trivial, ?_⟩
  rintro ⟨e, he, hye⟩
  rw [hW] at hyW
  by_cases hve : v ∈ e
  · exact cone_at_node hfan hmin he hve hye hyW
  · exact heps e ⟨he, hve⟩ y hye hyr

/-- A slab along the edge of a dart that does not meet the fan and is in the wedges at the dart
and at the next dart of its face. -/
theorem exists_slab (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v u : Space}
    (hd : (v, u) ∈ dartsOfHyp E V) :
    ∃ δ : ℝ, 0 < δ ∧ slab v u δ ⊆ yfan 0 E ∧ slab v u δ ⊆ wDartFan 0 V E v u ∧
      slab v u δ ⊆ wDartFan 0 V E (ffOfHyp 0 V E (v, u)).1 (ffOfHyp 0 V E (v, u)).2 := by
  obtain ⟨w, -, hu, hT1, hW, hmin⟩ := dart_geom hfan hfs hd
  have ho : {v, u} ∈ E := hu
  obtain ⟨t, hff, ht, htv⟩ := ff_dart hfan ho
  have hd' : (u, t) ∈ dartsOfHyp E V := Or.inl ht
  obtain ⟨w', hw', -, hT2, hW', hmin'⟩ := dart_geom hfan hfs hd'
  rw [htv] at hw'
  subst hw'
  have hM : 0 < inner ℝ (cross v u) (cross v u) := by
    rcases (real_inner_self_nonneg (x := cross v u)).lt_or_eq with h | h
    · exact h
    · have hm0 : cross v u = 0 := inner_self_eq_zero.1 h.symm
      rw [show triple v u w = inner ℝ (cross v u) w by tr, hm0, inner_zero_left] at hT1
      exact absurd hT1 (lt_irrefl _)
  have hvV : v ∈ V := hfan.1 ⟨{v, u}, ho, by simp⟩
  have huV : u ∈ V := hfan.1 ⟨{v, u}, ho, by simp⟩
  have h0 : (0 : Space) ∉ V := hfan.2.2.2.1
  have h0v : (0 : Space) ≠ v := fun h => h0 (h ▸ hvV)
  have h0u : (0 : Space) ≠ u := fun h => h0 (h ▸ huV)
  have hvu : v ≠ u := graph_pair_ne hfan.2.1 ho
  have hcol : ¬ Collinear ℝ {0, v, u} := by
    have := hfan.2.2.2.2.1 _ ho
    rwa [singleton_union] at this
  -- the edges away from `v` and `u`
  obtain ⟨η, hη0, hη⟩ := exists_common_lower
    ((finite_edges hfan).subset (sep_subset E fun e => v ∉ e ∧ u ∉ e))
    (fun e η => ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → ∀ z ∈ affGe {0} e,
      η * (α + β) ≤ dist (α • v + β • u) z)
    (fun e a b hab h α β hα hβ z hz =>
      (mul_le_mul_of_nonneg_right hab (add_nonneg hα hβ)).trans (h α β hα hβ z hz))
    (fun e he => cone_sep (edge_cone hfan he.1) fun α β hα hβ hm => by
      have hdis : ({v, u} : Set Space) ∩ e = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
        rcases hz.1 with hzv | hzu
        · rw [hzv] at hz; exact he.2.1 hz.2
        · rw [mem_singleton_iff.1 hzu] at hz; exact he.2.2 hz.2
      exact lin_indep_pair hcol (cones_inter hfan ho he.1 hdis
        ((affGe_pair_iff h0v h0u hvu).2 ⟨α, β, hα, hβ, rfl⟩) hm))
  obtain ⟨X1, hX1⟩ : ∃ X, X = triple v (cross v u) w := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X, X = triple u t (cross v u) := ⟨_, rfl⟩
  have p1 : 0 < triple v u w / (|X1| + 1) := by positivity
  have p2 : 0 < triple u t v / (|X2| + 1) := by positivity
  have p3 : 0 < η / (‖cross v u‖ + 1) := by positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (min (triple v u w / (|X1| + 1)) (triple u t v / (|X2| + 1)))
      (η / (‖cross v u‖ + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (lt_min p1 p2) p3
  have hδ1 : δ * (|X1| + 1) ≤ triple v u w := by
    rw [← le_div_iff₀ (by positivity), hδdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ * (|X2| + 1) ≤ triple u t v := by
    rw [← le_div_iff₀ (by positivity), hδdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ * ‖cross v u‖ ≤ η := by
    have : δ * (‖cross v u‖ + 1) ≤ η := by
      rw [← le_div_iff₀ (by positivity), hδdef]
      exact min_le_right _ _
    nlinarith
  have hSW : ∀ y ∈ slab v u δ, 0 < triple v u y ∧ 0 < triple v y w := by
    rintro y ⟨α, β, γ, hα, hβ, hγ, h1, h2, rfl⟩
    constructor
    · rw [show triple v u (α • v + β • u + γ • cross v u) =
        γ * inner ℝ (cross v u) (cross v u) by tr]
      exact mul_pos hγ hM
    · rw [show triple v (α • v + β • u + γ • cross v u) w =
        β * triple v u w + γ * triple v (cross v u) w by tr, ← hX1]
      exact lin_pos hβ hγ h2 hδ1
  have hSW' : ∀ y ∈ slab v u δ, 0 < triple u t y ∧ 0 < triple u y v := by
    rintro y ⟨α, β, γ, hα, hβ, hγ, h1, h2, rfl⟩
    constructor
    · rw [show triple u t (α • v + β • u + γ • cross v u) =
        α * triple u t v + γ * triple u t (cross v u) by tr, ← hX2]
      exact lin_pos hα hγ h1 hδ2
    · rw [show triple u (α • v + β • u + γ • cross v u) v =
        γ * inner ℝ (cross v u) (cross v u) by tr]
      exact mul_pos hγ hM
  refine ⟨δ, hδ0, fun y hy => ⟨trivial, ?_⟩, fun y hy => by rw [hW]; exact hSW y hy,
    fun y hy => by rw [hff, hW']; exact hSW' y hy⟩
  rintro ⟨e, he, hye⟩
  by_cases hve : v ∈ e
  · exact cone_at_node hfan hmin he hve hye (hSW y hy)
  by_cases hue : u ∈ e
  · exact cone_at_node hfan hmin' he hue hye (hSW' y hy)
  · exact slab_far hη0 (hη e ⟨he, hve, hue⟩) hδ3 hy hye

/-! ### Leading into a component -/

/-- The property that defines `dart_leads_into1`. -/
def LeadsPred (V : Set Space) (E : Set (Set Space)) (d : Space × Space) (s : Set Space) : Prop :=
  s ∈ topologicalComponentYfan 0 E ∧ ∃ eps : ℝ, eps < 1 ∧ rwDartFan 0 V E d.1 d.2 eps ⊆ s

theorem dartLeadsInto1_spec {d : Space × Space} (h : ∃ s, LeadsPred V E d s) :
    LeadsPred V E d (dartLeadsInto1 0 V E d) :=
  Classical.epsilon_spec h

theorem comp_eq_of_mem {s s' : Set Space} (hs : s ∈ topologicalComponentYfan 0 E)
    (hs' : s' ∈ topologicalComponentYfan 0 E) {z : Space} (hz : z ∈ s) (hz' : z ∈ s') :
    s = s' := by
  obtain ⟨y, hy, rfl⟩ := hs
  obtain ⟨y', hy', rfl⟩ := hs'
  rw [connComp_eq hy] at hz ⊢
  rw [connComp_eq hy'] at hz' ⊢
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

theorem subset_comp {s : Set Space} (hs : s ∈ topologicalComponentYfan 0 E) {A : Set Space}
    (hA : IsPreconnected A) (hAY : A ⊆ yfan 0 E) {y : Space} (hyA : y ∈ A) (hys : y ∈ s) :
    A ⊆ s := by
  obtain ⟨y0, hy0, rfl⟩ := hs
  obtain ⟨t, ht, htY, hy0t, hyt⟩ := hys
  intro z hz
  exact ⟨t ∪ A, IsPreconnected.union y hyt hyA ht hA, union_subset htY hAY, Or.inl hy0t,
    Or.inr hz⟩

/-- The region at a dart is in a topological component. -/
theorem leads_exists (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d : Space × Space}
    (hd : d ∈ dartsOfHyp E V) : ∃ s, LeadsPred V E d s := by
  obtain ⟨v, u⟩ := d
  obtain ⟨w, -, hu, hT1, hW, hmin⟩ := dart_geom hfan hfs hd
  have hvV : v ∈ V := hfan.1 ⟨{v, u}, hu, by simp⟩
  have hv0 : v ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hvV)
  obtain ⟨eps, h0, h1, hsub⟩ := rw_subset_yfan hfan hvV hW hmin
  obtain ⟨δ, hδ, -, hSW, -⟩ := exists_slab hfan hfs hd
  obtain ⟨y, hyS, hyr⟩ := (slab_point v u hδ).1 eps h1 hv0
  have hyrw : y ∈ rwDartFan 0 V E v u eps := ⟨hSW hyS, hyr⟩
  have hconv : Convex ℝ (rwDartFan 0 V E v u eps) := by
    unfold rwDartFan
    rw [hW]
    exact ((convex_triple_right v u).inter (convex_triple_mid v w)).inter (convex_rcone h0)
  exact ⟨connComp (yfan 0 E) y, ⟨y, hsub hyrw, rfl⟩, eps, h1,
    fun z hz => ⟨_, hconv.isPreconnected, hsub, hyrw, hz⟩⟩

/-- The regions at a dart and at the next dart of its face are in the same component. -/
theorem leads_face (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d : Space × Space}
    (hd : d ∈ dartsOfHyp E V) {s s' : Set Space} (hs : LeadsPred V E d s)
    (hs' : LeadsPred V E (ffOfHyp 0 V E d) s') : s = s' := by
  obtain ⟨v, u⟩ := d
  obtain ⟨hsT, e1, he1, hrw⟩ := hs
  obtain ⟨hsT', e2, he2, hrw'⟩ := hs'
  obtain ⟨δ, hδ, hSY, hSW, hSW'⟩ := exists_slab hfan hfs hd
  have ho : {v, u} ∈ E := (dart_facts hfan hfs hd).1
  have hvV : v ∈ V := hfan.1 ⟨{v, u}, ho, by simp⟩
  have huV : u ∈ V := hfan.1 ⟨{v, u}, ho, by simp⟩
  have hv0 : v ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hvV)
  have hu0 : u ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ huV)
  obtain ⟨t, hff, -, -⟩ := ff_dart hfan ho
  rw [hff] at hrw' hSW'
  obtain ⟨y1, hy1S, hy1r⟩ := (slab_point v u hδ).1 e1 he1 hv0
  obtain ⟨y2, hy2S, hy2r⟩ := (slab_point v u hδ).2 e2 he2 hu0
  have hpre := (convex_slab v u δ).isPreconnected
  have h1 : slab v u δ ⊆ s := subset_comp hsT hpre hSY hy1S (hrw ⟨hSW hy1S, hy1r⟩)
  have h2 : slab v u δ ⊆ s' := subset_comp hsT' hpre hSY hy2S (hrw' ⟨hSW' hy2S, hy2r⟩)
  exact comp_eq_of_mem hsT hsT' (h1 hy1S) (h2 hy1S)

/-- Each face of the hypermap of a fully surrounded fan leads into a topological component of
the complement of the fan. -/
theorem face_leads (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    ∀ f ∈ (hypermapOfFan V E).faceSet,
      dartsetLeadsInto 0 V E f ∈ topologicalComponentYfan 0 E := by
  intro f hf
  rw [hypermapOfFan_eq hfan] at hf
  obtain ⟨hdart, -, -, hface⟩ := ELMS_OF_HYPERMAP_HYP hfan
  unfold Hypermap.faceSet at hf
  rw [hdart, hface] at hf
  obtain ⟨d0, hd0, rfl⟩ := hf
  have hperm := (HYP_is_hypermap hfan).2.2.2.1
  have hconst : ∀ n, dartLeadsInto1 0 V E ((ffOfHyp 0 V E)^[n] d0) =
      dartLeadsInto1 0 V E d0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ← ih]
      have hdn := iterate_orbit hperm n hd0
      have hdn1 : ffOfHyp 0 V E ((ffOfHyp 0 V E)^[n] d0) ∈ dartsOfHyp E V := by
        have := iterate_orbit hperm (n + 1) hd0
        rwa [iterate_succ_apply'] at this
      exact (leads_face hfan hfs hdn (dartLeadsInto1_spec (leads_exists hfan hfs hdn))
        (dartLeadsInto1_spec (leads_exists hfan hfs hdn1))).symm
  have hex : ∃ s, ∀ y ∈ orbitMap (ffOfHyp 0 V E) d0, s = dartLeadsInto1 0 V E y :=
    ⟨_, by rintro y ⟨n, -, rfl⟩; exact (hconst n).symm⟩
  have hs := Classical.epsilon_spec hex
  have : dartsetLeadsInto 0 V E (orbitMap (ffOfHyp 0 V E) d0) = dartLeadsInto1 0 V E d0 :=
    hs d0 ⟨0, le_rfl, rfl⟩
  rw [this]
  exact (dartLeadsInto1_spec (leads_exists hfan hfs hd0)).1

/-- A conforming fan has a planar hypermap, given that the hypermap is connected
(`WGVWSKE`). -/
theorem planar_of_conforming_of_connected (hfan : FAN 0 V E) (hconf : conforming V E)
    (hconn : (hypermapOfFan V E).numberOfComponents = 1) : (hypermapOfFan V E).Planar :=
  planar_of_conforming_of'' hfan hconf hconn (face_leads hfan hconf.1)

end

end Kepler.Sample
