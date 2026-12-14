/-
Sample port, seventh part: Flyspeck's `WGVWSKE` and `GGRLKHP`.  The hypermap of a conforming fan
is connected, hence planar.

The proof of connectedness is direct.  For a set `S` of darts closed under the three maps, let
`region S` be the union of the topological components that the darts of `S` lead into and of the
cones (without `0`) over the edges of the darts of `S`.

* `region_open`: `region S` is open.  Near a point inside the cone over an edge, a neighbourhood
  is made of the cone and of the two slabs on its sides (`nbhd_interior`); near a point on the
  ray of a node `v`, a circular cone around `v` is made of the cones over the edges at `v` and of
  the wedges between them (`nbhd_node`);
* `region_disjoint`: the regions of two disjoint closed sets of darts are disjoint.  This uses
  `conforming_bijection`, and that the darts at a node are one orbit of the node map
  (`azimCycle_orbit`);
* the regions of a combinatorial component and of its complement cover the space without `0`,
  which is connected: so the complement is empty (`connected_of_conforming`).
-/
import KeplerSample.LeadsInto
import Mathlib.Analysis.Normed.Module.Connected

namespace Kepler.Sample
open Set Function Real Metric

/-! ### The azimuth cycle is one cycle -/

theorem azim_sub {x v a b p : Space} (ha : ¬ Collinear ℝ {x, v, a})
    (hb : ¬ Collinear ℝ {x, v, b}) (hp : ¬ Collinear ℝ {x, v, p})
    (h : azim x v a b ≤ azim x v a p) : azim x v b p = azim x v a p - azim x v a b := by
  have := azim_lt x v b p
  rcases azim_add ha hb hp with h' | h' <;> linarith

/-- In a set closed under the azimuth cycle, the element nearest to `p` clockwise: `p` is in
its half plane or strictly before the next element. -/
theorem exists_nearest {W S : Set Space} {x v p : Space} (hW : CyclicAt x v W) (hS : S ⊆ W)
    (hne : S.Nonempty) (hcl : ∀ a ∈ S, azimCycle W x v a ∈ S) (hp : ¬ Collinear ℝ {x, v, p}) :
    ∃ a ∈ S, ¬ W ⊆ {a} → azim x v a p = 0 ∨
      (0 < azim x v a p ∧ azim x v a p < azim x v a (azimCycle W x v a)) := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S (fun a => azim x v a p) (hW.1.subset hS) hne
  refine ⟨a, ha, fun hns => ?_⟩
  obtain ⟨s1, s2, -⟩ := azimCycle_spec hW (hS ha) hns
  by_cases h0 : azim x v a p = 0
  · exact Or.inl h0
  · refine Or.inr ⟨lt_of_le_of_ne (azim_nonneg _ _ _ _) (Ne.symm h0), ?_⟩
    by_contra hle
    have hle' := not_lt.1 hle
    have e := azim_sub (hW.2.1 a (hS ha)) (hW.2.1 _ s2) hp hle'
    have h1 : azim x v a p ≤ azim x v (azimCycle W x v a) p := hmin _ (hcl a ha)
    have h2 : azim x v a (azimCycle W x v a) = 0 := by
      have := azim_nonneg x v a (azimCycle W x v a); linarith
    exact s1 (hW.2.2 a (hS ha) _ s2 h2).symm

theorem azimCycle_orbit {W : Set Space} {x v a b : Space} (hW : CyclicAt x v W) (ha : a ∈ W)
    (hb : b ∈ W) : ∃ n : ℕ, (azimCycle W x v)^[n] a = b := by
  by_contra hno
  have hmaps := (azimCycle_bijOn hW).mapsTo
  have hSW : {y | ∃ n : ℕ, (azimCycle W x v)^[n] a = y} ⊆ W := by
    rintro y ⟨n, rfl⟩; exact hmaps.iterate n ha
  obtain ⟨c, hcS, hc⟩ := exists_nearest (p := b) hW hSW ⟨a, 0, rfl⟩
    (by rintro y ⟨n, rfl⟩; exact ⟨n + 1, iterate_succ_apply' _ _ _⟩) (hW.2.1 b hb)
  have hcW := hSW hcS
  obtain ⟨n, hn⟩ := hcS
  have hbc : b ≠ c := fun h => hno ⟨n, by rw [hn, h]⟩
  have hns : ¬ W ⊆ {c} := fun h => hbc (h hb)
  obtain ⟨-, -, s3⟩ := azimCycle_spec hW hcW hns
  rcases hc hns with h0 | ⟨-, h2⟩
  · exact hbc (hW.2.2 c hcW b hb h0).symm
  · exact absurd (s3 b hb hbc) (not_le.2 h2)

/-! ### Paths in a hypermap -/

theorem Hypermap.isPath_congr {α : Type*} (H : Hypermap α) {p q : ℕ → α} :
    ∀ n, (∀ k ≤ n, p k = q k) → H.isPath p n → H.isPath q n := by
  intro n
  induction n with
  | zero => intro _ _; simp [Hypermap.isPath]
  | succ n ih =>
    intro h hp
    simp only [Hypermap.isPath] at hp ⊢
    refine ⟨ih (fun k hk => h k (Nat.le_succ_of_le hk)) hp.1, ?_⟩
    rw [← h n (Nat.le_succ n), ← h (n + 1) le_rfl]; exact hp.2

theorem Hypermap.inComponent_step {α : Type*} (H : Hypermap α) {x y z : α}
    (h : H.isInComponent x y) (hs : H.goOneStep y z) : H.isInComponent x z := by
  classical
  obtain ⟨p, n, h0, hn, hp⟩ := h
  refine ⟨fun k => if k ≤ n then p k else z, n + 1, ?_, ?_, ?_⟩
  · simp [h0]
  · simp
  · simp only [Hypermap.isPath]
    refine ⟨H.isPath_congr n (fun k hk => by simp [hk]) hp, ?_⟩
    rw [if_pos le_rfl, if_neg (Nat.not_succ_le_self n), hn]; exact hs

/-! ### Vectors in the frame of an edge -/

/-- A multiple of the coefficient of `v` in the frame `v, u, cross v u`. -/
noncomputable def coA (v u q : Space) : ℝ := inner ℝ q v * inner ℝ u u - inner ℝ q u * inner ℝ u v

/-- A multiple of the coefficient of `cross v u`. -/
noncomputable def coC (v u q : Space) : ℝ := inner ℝ q (cross v u)

theorem continuous_coA (v u : Space) : Continuous (coA v u) := by unfold coA; fun_prop
theorem continuous_coC (v u : Space) : Continuous (coC v u) := by unfold coC; fun_prop

theorem cross_swap (v u : Space) : cross u v = -cross v u := by
  refine ext_inner_right ℝ fun c => ?_
  simp only [inner_coord, cross_0, cross_1, cross_2, PiLp.neg_apply]; ring

theorem frame_expand (v u q : Space) : inner ℝ (cross v u) (cross v u) • q =
    coA v u q • v + coA u v q • u + coC v u q • cross v u := by
  refine ext_inner_right ℝ fun c => ?_
  simp only [coA, coC, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

theorem coA_combo (v u : Space) (α β : ℝ) :
    coA v u (α • v + β • u) = α * inner ℝ (cross v u) (cross v u) ∧
      coA u v (α • v + β • u) = β * inner ℝ (cross v u) (cross v u) ∧
      coC v u (α • v + β • u) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [coA, coC, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring

theorem slab_mono {v u : Space} {δ δ' : ℝ} (h : δ ≤ δ') : slab v u δ ⊆ slab v u δ' := by
  rintro y ⟨α, β, γ, hα, hβ, hγ, h1, h2, rfl⟩
  exact ⟨α, β, γ, hα, hβ, hγ, h1.trans_le (mul_le_mul_of_nonneg_right h hα.le),
    h2.trans_le (mul_le_mul_of_nonneg_right h hβ.le), rfl⟩

/-! ### Darts and components -/

section
variable {V : Set Space} {E : Set (Set Space)}

theorem ee_dart {d : Space × Space} (hd : d ∈ dartsOfHyp E V) :
    eeOfHyp 0 V E d = (d.2, d.1) := by
  unfold eeOfHyp; rw [if_pos hd]

theorem dart_wedge (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v u : Space}
    (hd : (v, u) ∈ dartsOfHyp E V) :
    wDartFan 0 V E v u = wedge 0 v u (azimCycle (EE v E) 0 v u) := by
  obtain ⟨hu, hns, -, -⟩ := dart_facts hfan hfs hd
  have hW := fan_cyclicAt hfan v
  obtain ⟨s1, s2, -⟩ := azimCycle_spec hW hu hns
  have hc : 1 < (setOfEdge v V E).ncard := by
    rw [setOfEdge_eq hfan]
    exact (one_lt_ncard_iff hW.1).2 ⟨u, _, hu, s2, s1.symm⟩
  unfold wDartFan
  simp only [hc, ↓reduceIte]
  rw [sigmaFan_eq hfan hu]

theorem node_mem_cone (hfan : FAN 0 V E) {e : Set Space} (he : e ∈ E) {a : Space} (ha : a ∈ e) :
    a ∈ affGe {0} e := by
  obtain ⟨x, y, rfl, -, -, h0x, h0y, hxy, -⟩ := edge_pair hfan he
  rcases ha with h | h
  · rw [h]; exact (affGe_pair_iff h0x h0y hxy).2 ⟨1, 0, zero_le_one, le_rfl, by simp⟩
  · have h' : a = y := h
    rw [h']; exact (affGe_pair_iff h0x h0y hxy).2 ⟨0, 1, le_rfl, zero_le_one, by simp⟩

/-- The facts on the edge of a dart. -/
theorem dart_edge (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v u : Space}
    (hd : (v, u) ∈ dartsOfHyp E V) :
    {v, u} ∈ E ∧ v ∈ V ∧ u ∈ V ∧ (0 : Space) ≠ v ∧ (0 : Space) ≠ u ∧ v ≠ u := by
  have ho : {v, u} ∈ E := (dart_facts hfan hfs hd).1
  have hvV : v ∈ V := hfan.1 ⟨{v, u}, ho, by simp⟩
  have huV : u ∈ V := hfan.1 ⟨{v, u}, ho, by simp⟩
  have h0 : (0 : Space) ∉ V := hfan.2.2.2.1
  exact ⟨ho, hvV, huV, fun h => h0 (h ▸ hvV), fun h => h0 (h ▸ huV), graph_pair_ne hfan.2.1 ho⟩

theorem leads_spec (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d : Space × Space}
    (hd : d ∈ dartsOfHyp E V) : LeadsPred V E d (dartLeadsInto1 0 V E d) :=
  dartLeadsInto1_spec (leads_exists hfan hfs hd)

theorem comp_subset_yfan {s : Set Space} (hs : s ∈ topologicalComponentYfan 0 E) :
    s ⊆ yfan 0 E := by
  obtain ⟨y, -, rfl⟩ := hs
  rintro z ⟨t, -, htY, -, hz⟩
  exact htY hz

theorem isOpen_yfan (hfan : FAN 0 V E) : IsOpen (yfan 0 E) := by
  have : yfan 0 E = (⋃ e ∈ E, affGe {0} e)ᶜ := by
    ext p; simp [yfan, xfan]
  rw [this]
  exact (Set.Finite.isClosed_biUnion (finite_edges hfan)
    fun e he => (edge_cone hfan he).1).isOpen_compl

theorem comp_isOpen (hfan : FAN 0 V E) {s : Set Space} (hs : s ∈ topologicalComponentYfan 0 E) :
    IsOpen s := by
  obtain ⟨y, hy, rfl⟩ := hs
  rw [connComp_eq hy]
  exact (isOpen_yfan hfan).connectedComponentIn

theorem faceSet_eq (hfan : FAN 0 V E) :
    (hypermapOfFan V E).faceSet = setOfOrbits (dartsOfHyp E V) (ffOfHyp 0 V E) := by
  rw [hypermapOfFan_eq hfan]
  obtain ⟨hdart, -, -, hface⟩ := ELMS_OF_HYPERMAP_HYP hfan
  unfold Hypermap.faceSet
  rw [hdart, hface]

theorem leads_iterate (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) (n : ℕ) :
    dartLeadsInto1 0 V E ((ffOfHyp 0 V E)^[n] d0) = dartLeadsInto1 0 V E d0 := by
  have hperm := (HYP_is_hypermap hfan).2.2.2.1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ← ih]
    have hdn := iterate_orbit hperm n hd0
    have hdn1 : ffOfHyp 0 V E ((ffOfHyp 0 V E)^[n] d0) ∈ dartsOfHyp E V := by
      have := iterate_orbit hperm (n + 1) hd0
      rwa [iterate_succ_apply'] at this
    exact (leads_face hfan hfs hdn (leads_spec hfan hfs hdn) (leads_spec hfan hfs hdn1)).symm

theorem dartset_orbit (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) :
    dartsetLeadsInto 0 V E (orbitMap (ffOfHyp 0 V E) d0) = dartLeadsInto1 0 V E d0 := by
  have hex : ∃ s, ∀ y ∈ orbitMap (ffOfHyp 0 V E) d0, s = dartLeadsInto1 0 V E y :=
    ⟨_, by rintro y ⟨n, -, rfl⟩; exact (leads_iterate hfan hfs hd0 n).symm⟩
  exact Classical.epsilon_spec hex d0 ⟨0, le_rfl, rfl⟩

/-- Every point is in the cone over an edge or in the component of a dart. -/
theorem cover (hfan : FAN 0 V E) (hconf : conforming V E) (p : Space) :
    ∃ d ∈ dartsOfHyp E V, p ∈ dartLeadsInto1 0 V E d ∨ p ∈ affGe {0} {d.1, d.2} := by
  by_cases hx : p ∈ xfan 0 E
  · obtain ⟨e, he, hpe⟩ := hx
    obtain ⟨a, b, rfl, -⟩ := edge_pair hfan he
    exact ⟨(a, b), Or.inl he, Or.inr hpe⟩
  · have hy : p ∈ yfan 0 E := ⟨trivial, hx⟩
    have hs : connComp (yfan 0 E) p ∈ topologicalComponentYfan 0 E := ⟨p, hy, rfl⟩
    obtain ⟨f, ⟨hf, hsf⟩, -⟩ := hconf.2.1 _ hs
    rw [faceSet_eq hfan] at hf
    obtain ⟨d0, hd0, rfl⟩ := hf
    rw [dartset_orbit hfan hconf.1 hd0] at hsf
    refine ⟨d0, hd0, Or.inl ?_⟩
    rw [← hsf]
    exact ⟨{p}, isPreconnected_singleton, singleton_subset_iff.2 hy, rfl, rfl⟩

theorem rcone_avoid (hfan : FAN 0 V E) {v : Space} (hvV : v ∈ V) :
    ∃ eps : ℝ, 0 ≤ eps ∧ eps < 1 ∧
      ∀ e ∈ E, v ∉ e → ∀ y ∈ affGe {0} e, y ∉ rconeFan 0 v eps := by
  obtain ⟨eps, h0, h1, heps⟩ := exists_common_upper
    ((finite_edges hfan).subset (sep_subset E fun e => v ∉ e))
    (fun e eps => ∀ y ∈ affGe {0} e, y ∉ rconeFan 0 v eps)
    (fun e a b hab h y hy hyb => h y hy (rcone_mono hab hyb))
    (fun e he => cone_avoid_rcone (edge_cone hfan he.1) (node_notMem_cone hfan hvV he.1 he.2))
  exact ⟨eps, h0, h1, fun e he hve => heps e ⟨he, hve⟩⟩

/-- The region at a dart, for a cone that avoids the edges away from the node, is in the
component of the dart. -/
theorem rw_subset_leads (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v u : Space}
    (hd : (v, u) ∈ dartsOfHyp E V) {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps < 1)
    (havoid : ∀ e ∈ E, v ∉ e → ∀ y ∈ affGe {0} e, y ∉ rconeFan 0 v eps) :
    rwDartFan 0 V E v u eps ⊆ dartLeadsInto1 0 V E (v, u) := by
  obtain ⟨w, -, hu, -, hW, hmin⟩ := dart_geom hfan hfs hd
  have hvV : v ∈ V := hfan.1 ⟨{v, u}, hu, by simp⟩
  have hv0 : v ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hvV)
  have hsub : rwDartFan 0 V E v u eps ⊆ yfan 0 E := by
    rintro y ⟨hyW, hyr⟩
    refine ⟨trivial, ?_⟩
    rintro ⟨e, he, hye⟩
    rw [hW] at hyW
    by_cases hve : v ∈ e
    · exact cone_at_node hfan hmin he hve hye hyW
    · exact havoid e he hve y hye hyr
  have hconv : Convex ℝ (rwDartFan 0 V E v u eps) := by
    unfold rwDartFan
    rw [hW]
    exact ((convex_triple_right v u).inter (convex_triple_mid v w)).inter (convex_rcone h0)
  obtain ⟨hsT, e1, he1, hrw⟩ := leads_spec hfan hfs hd
  obtain ⟨δ, hδ, -, hSW, -⟩ := exists_slab hfan hfs hd
  obtain ⟨y, hyS, hyr⟩ := (slab_point v u hδ).1 (max eps e1) (max_lt h1 he1) hv0
  exact subset_comp hsT hconv.isPreconnected hsub ⟨hSW hyS, rcone_mono (le_max_left _ _) hyr⟩
    (hrw ⟨hSW hyS, rcone_mono (le_max_right _ _) hyr⟩)

theorem slab_subset_leads (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v u : Space}
    (hd : (v, u) ∈ dartsOfHyp E V) {δ : ℝ} (hδ : 0 < δ) (hSY : slab v u δ ⊆ yfan 0 E)
    (hSW : slab v u δ ⊆ wDartFan 0 V E v u) :
    slab v u δ ⊆ dartLeadsInto1 0 V E (v, u) := by
  obtain ⟨hsT, e1, he1, hrw⟩ := leads_spec hfan hfs hd
  have hv0 : v ≠ 0 := (dart_edge hfan hfs hd).2.2.2.1.symm
  obtain ⟨y, hyS, hyr⟩ := (slab_point v u hδ).1 e1 he1 hv0
  exact subset_comp hsT (convex_slab v u δ).isPreconnected hSY hyS (hrw ⟨hSW hyS, hyr⟩)

/-! ### Closed sets of darts and their regions -/

/-- A set of darts closed under the three maps. -/
def DartClosed (V : Set Space) (E : Set (Set Space)) (S : Set (Space × Space)) : Prop :=
  S ⊆ dartsOfHyp E V ∧ (∀ d ∈ S, eeOfHyp 0 V E d ∈ S) ∧ (∀ d ∈ S, nnOfHyp 0 V E d ∈ S) ∧
    ∀ d ∈ S, ffOfHyp 0 V E d ∈ S

/-- The components that the darts of `S` lead into, and the cones over their edges. -/
def region (V : Set Space) (E : Set (Set Space)) (S : Set (Space × Space)) : Set Space :=
  {p | (∃ d ∈ S, p ∈ dartLeadsInto1 0 V E d) ∨ (p ≠ 0 ∧ ∃ d ∈ S, p ∈ affGe {0} {d.1, d.2})}

variable {S S' : Set (Space × Space)}

theorem closed_swap (hS : DartClosed V E S) {v u : Space} (h : (v, u) ∈ S) : (u, v) ∈ S := by
  have := hS.2.1 _ h
  rwa [ee_dart (hS.1 h)] at this

theorem closed_node (hfan : FAN 0 V E) (hfs : fullySurrounded V E) (hS : DartClosed V E S)
    {v u b : Space} (h : (v, u) ∈ S) (hb : b ∈ EE v E) : (v, b) ∈ S := by
  have hall : ∀ n : ℕ, (v, (azimCycle (EE v E) 0 v)^[n] u) ∈ S := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [iterate_succ_apply']
      have := hS.2.2.1 _ ih
      rwa [(dart_facts hfan hfs (hS.1 ih)).2.2.2] at this
  obtain ⟨n, rfl⟩ := azimCycle_orbit (fan_cyclicAt hfan v) (dart_facts hfan hfs (hS.1 h)).1 hb
  exact hall n

theorem closed_face (hS : DartClosed V E S) {d : Space × Space} (h : d ∈ S) (n : ℕ) :
    (ffOfHyp 0 V E)^[n] d ∈ S := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact hS.2.2.2 _ ih

/-- The regions of two disjoint closed sets of darts are disjoint. -/
theorem region_disjoint (hfan : FAN 0 V E) (hconf : conforming V E) (hS : DartClosed V E S)
    (hS' : DartClosed V E S') (hdis : ∀ d ∈ S, d ∉ S') {p : Space} (h1 : p ∈ region V E S)
    (h2 : p ∈ region V E S') : False := by
  have hfs := hconf.1
  have hLC : ∀ {T T' : Set (Space × Space)}, DartClosed V E T → DartClosed V E T' →
      ∀ d ∈ T, ∀ d' ∈ T', p ∈ dartLeadsInto1 0 V E d → p ∈ affGe {0} {d'.1, d'.2} → False := by
    rintro T T' hT hT' d hd ⟨a, b⟩ hd' hp hp'
    exact (comp_subset_yfan (leads_spec hfan hfs (hT.1 hd)).1 hp).2
      ⟨{a, b}, (dart_facts hfan hfs (hT'.1 hd')).1, hp'⟩
  rcases h1 with ⟨d, hd, hp⟩ | ⟨hp0, ⟨a, b⟩, hd, hp⟩ <;>
    rcases h2 with ⟨d', hd', hp'⟩ | ⟨-, ⟨a', b'⟩, hd', hp'⟩
  · have sp := leads_spec hfan hfs (hS.1 hd)
    have sp' := leads_spec hfan hfs (hS'.1 hd')
    have heq := comp_eq_of_mem sp.1 sp'.1 hp hp'
    obtain ⟨g, -, huniq⟩ := hconf.2.1 _ sp.1
    have e1 := huniq (orbitMap (ffOfHyp 0 V E) d)
      ⟨by rw [faceSet_eq hfan]; exact ⟨d, hS.1 hd, rfl⟩, (dartset_orbit hfan hfs (hS.1 hd)).symm⟩
    have e2 := huniq (orbitMap (ffOfHyp 0 V E) d')
      ⟨by rw [faceSet_eq hfan]; exact ⟨d', hS'.1 hd', rfl⟩,
        by rw [dartset_orbit hfan hfs (hS'.1 hd')]; exact heq⟩
    have hmem : d' ∈ orbitMap (ffOfHyp 0 V E) d := by
      rw [e1, ← e2]; exact ⟨0, le_rfl, rfl⟩
    obtain ⟨n, -, hn⟩ := hmem
    rw [hn] at hd'
    exact hdis _ (closed_face hS hd n) hd'
  · exact hLC hS hS' d hd (a', b') hd' hp hp'
  · exact hLC hS' hS d' hd' (a, b) hd hp' hp
  · have he : {a, b} ∈ E := (dart_facts hfan hfs (hS.1 hd)).1
    have he' : {a', b'} ∈ E := (dart_facts hfan hfs (hS'.1 hd')).1
    have h7 := hfan.2.2.2.2.2 {a, b} {a', b'} (Or.inl he) (Or.inl he')
    have hpi : p ∈ affGe {0} (({a, b} : Set Space) ∩ {a', b'}) := by
      rw [← h7]; exact ⟨hp, hp'⟩
    obtain ⟨w, hw, hw'⟩ : (({a, b} : Set Space) ∩ {a', b'}).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, affGe_empty] at hpi
      exact hp0 hpi
    obtain ⟨c, hc⟩ : ∃ c, (w, c) ∈ S := by
      rcases hw with h | h
      · rw [h]; exact ⟨b, hd⟩
      · have h' : w = b := h
        rw [h']; exact ⟨a, closed_swap hS hd⟩
    obtain ⟨c', hc'⟩ : ∃ c, (w, c) ∈ S' := by
      rcases hw' with h | h
      · rw [h]; exact ⟨b', hd'⟩
      · have h' : w = b' := h
        rw [h']; exact ⟨a', closed_swap hS' hd'⟩
    exact hdis _ (closed_node hfan hfs hS hc (dart_facts hfan hfs (hS'.1 hc')).1) hc'

/-- A neighbourhood of a point inside the cone over an edge. -/
theorem nbhd_interior (hfan : FAN 0 V E) (hfs : fullySurrounded V E) (hS : DartClosed V E S)
    {v u : Space} (h : (v, u) ∈ S) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ U ⊆ region V E S, IsOpen U ∧ α • v + β • u ∈ U := by
  have hd := hS.1 h
  have h' := closed_swap hS h
  have hd' := hS.1 h'
  obtain ⟨-, -, -, h0v, h0u, hvu⟩ := dart_edge hfan hfs hd
  obtain ⟨w, -, -, hT1, -, -⟩ := dart_geom hfan hfs hd
  have hM : 0 < inner ℝ (cross v u) (cross v u) := by
    rcases (real_inner_self_nonneg (x := cross v u)).lt_or_eq with h | h
    · exact h
    · have hm0 : cross v u = 0 := inner_self_eq_zero.1 h.symm
      rw [show triple v u w = inner ℝ (cross v u) w by
          simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2]; ring,
        hm0, inner_zero_left] at hT1
      exact absurd hT1 (lt_irrefl _)
  obtain ⟨δ1, hδ1, hY1, hW1, -⟩ := exists_slab hfan hfs hd
  obtain ⟨δ2, hδ2, hY2, hW2, -⟩ := exists_slab hfan hfs hd'
  have hL1 := slab_subset_leads hfan hfs hd hδ1 hY1 hW1
  have hL2 := slab_subset_leads hfan hfs hd' hδ2 hY2 hW2
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min δ1 δ2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min hδ1 hδ2
  have hle1 : δ ≤ δ1 := by rw [hδdef]; exact min_le_left _ _
  have hle2 : δ ≤ δ2 := by rw [hδdef]; exact min_le_right _ _
  have hexp := frame_expand v u
  obtain ⟨eA, eB, eC⟩ := coA_combo v u α β
  obtain ⟨M, hMdef⟩ : ∃ M, M = inner ℝ (cross v u) (cross v u) := ⟨_, rfl⟩
  rw [← hMdef] at hM hexp eA eB
  have cA := continuous_coA v u
  have cB := continuous_coA u v
  have cC := continuous_coC v u
  refine ⟨{q | 0 < coA v u q ∧ 0 < coA u v q ∧ coC v u q < δ * coA v u q ∧
    coC v u q < δ * coA u v q ∧ -coC v u q < δ * coA v u q ∧ -coC v u q < δ * coA u v q},
    ?_, ?_, ?_⟩
  · rintro q ⟨qa, qb, c1, c2, c3, c4⟩
    have hi : 0 < M⁻¹ := inv_pos.2 hM
    have hq : q = (M⁻¹ * coA v u q) • v + (M⁻¹ * coA u v q) • u +
        (M⁻¹ * coC v u q) • cross v u := by
      calc q = M⁻¹ • (M • q) := by rw [smul_smul, inv_mul_cancel₀ hM.ne', one_smul]
        _ = _ := by rw [hexp q, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have pa : 0 < M⁻¹ * coA v u q := mul_pos hi qa
    have pb : 0 < M⁻¹ * coA u v q := mul_pos hi qb
    have t1 : M⁻¹ * coC v u q < δ * (M⁻¹ * coA v u q) := by
      have := mul_lt_mul_of_pos_left c1 hi
      linarith [mul_left_comm M⁻¹ δ (coA v u q)]
    have t2 : M⁻¹ * coC v u q < δ * (M⁻¹ * coA u v q) := by
      have := mul_lt_mul_of_pos_left c2 hi
      linarith [mul_left_comm M⁻¹ δ (coA u v q)]
    have t3 : M⁻¹ * -coC v u q < δ * (M⁻¹ * coA v u q) := by
      have := mul_lt_mul_of_pos_left c3 hi
      linarith [mul_left_comm M⁻¹ δ (coA v u q)]
    have t4 : M⁻¹ * -coC v u q < δ * (M⁻¹ * coA u v q) := by
      have := mul_lt_mul_of_pos_left c4 hi
      linarith [mul_left_comm M⁻¹ δ (coA u v q)]
    rcases lt_trichotomy (coC v u q) 0 with hneg | hzero | hpos
    · have hs : q ∈ slab u v δ := by
        refine ⟨_, _, _, pb, pa, mul_pos hi (neg_pos.2 hneg), t4, t3, ?_⟩
        rw [cross_swap v u]
        conv_lhs => rw [hq]
        module
      exact Or.inl ⟨(u, v), h', hL2 (slab_mono hle2 hs)⟩
    · rw [hzero, mul_zero, zero_smul, add_zero] at hq
      refine Or.inr ⟨?_, (v, u), h, (affGe_pair_iff h0v h0u hvu).2 ⟨_, _, pa.le, pb.le, hq⟩⟩
      intro q0
      rw [q0] at qa
      simp [coA] at qa
    · have hs : q ∈ slab v u δ := ⟨_, _, _, pa, pb, mul_pos hi hpos, t1, t2, hq⟩
      exact Or.inl ⟨(v, u), h, hL1 (slab_mono hle1 hs)⟩
  · have dA : Continuous fun q => δ * coA v u q := continuous_const.mul cA
    have dB : Continuous fun q => δ * coA u v q := continuous_const.mul cB
    have nC : Continuous fun q => -coC v u q := cC.neg
    have z : Continuous fun _ : Space => (0 : ℝ) := continuous_const
    have hopen := (isOpen_lt z cA).inter ((isOpen_lt z cB).inter
      ((isOpen_lt cC dA).inter ((isOpen_lt cC dB).inter
        ((isOpen_lt nC dA).inter (isOpen_lt nC dB)))))
    exact hopen
  · have pa := mul_pos hα hM
    have pb := mul_pos hβ hM
    show 0 < coA v u (α • v + β • u) ∧ 0 < coA u v (α • v + β • u) ∧
      coC v u (α • v + β • u) < δ * coA v u (α • v + β • u) ∧
      coC v u (α • v + β • u) < δ * coA u v (α • v + β • u) ∧
      -coC v u (α • v + β • u) < δ * coA v u (α • v + β • u) ∧
      -coC v u (α • v + β • u) < δ * coA u v (α • v + β • u)
    rw [eA, eB, eC, neg_zero]
    exact ⟨pa, pb, mul_pos hδ pa, mul_pos hδ pb, mul_pos hδ pa, mul_pos hδ pb⟩

/-- A neighbourhood of a point on the ray of a node. -/
theorem nbhd_node (hfan : FAN 0 V E) (hfs : fullySurrounded V E) (hS : DartClosed V E S)
    {v u : Space} (h : (v, u) ∈ S) {t : ℝ} (ht : 0 < t) :
    ∃ U ⊆ region V E S, IsOpen U ∧ t • v ∈ U := by
  have hd := hS.1 h
  obtain ⟨hu, hvV, -, h0v, h0u, hvu⟩ := dart_edge hfan hfs hd
  have hv0 : v ≠ 0 := h0v.symm
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  obtain ⟨eps, h0, h1, havoid⟩ := rcone_avoid hfan hvV
  refine ⟨rconeFan 0 v eps, ?_, isOpen_rcone v eps, ?_⟩
  swap
  · rw [mem_rcone, norm_smul, real_inner_smul_left, real_inner_self_eq_norm_sq,
      Real.norm_of_nonneg ht.le]
    nlinarith [mul_pos (mul_pos ht (mul_pos hvn hvn)) (sub_pos.2 h1)]
  intro q hq
  by_cases hcol : Collinear ℝ {0, v, q}
  · obtain ⟨c, rfl⟩ : ∃ c : ℝ, q = c • v := by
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
    have hc : 0 < c := by
      rw [mem_rcone, real_inner_smul_left, real_inner_self_eq_norm_sq] at hq
      by_contra hc'
      have h3 : c * ‖v‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc') (sq_nonneg _)
      have h4 : 0 ≤ ‖c • v‖ * ‖v‖ * eps := by positivity
      linarith
    exact Or.inr ⟨smul_ne_zero hc.ne' hv0, (v, u), h,
      (affGe_pair_iff h0v h0u hvu).2 ⟨c, 0, hc.le, le_rfl, by simp⟩⟩
  · have hW := fan_cyclicAt hfan v
    obtain ⟨a, ha, hnear⟩ := exists_nearest (p := q) hW Subset.rfl ⟨u, hu⟩
      (fun a ha => (azimCycle_bijOn hW).mapsTo ha) hcol
    have hda : (v, a) ∈ dartsOfHyp E V := Or.inl ha
    have hSa : (v, a) ∈ S := closed_node hfan hfs hS h ha
    obtain ⟨-, -, haV, -, h0a, hva⟩ := dart_edge hfan hfs hda
    rcases hnear (dart_facts hfan hfs hda).2.1 with hz | ⟨hp1, hp2⟩
    · obtain ⟨ρ, hh, hρ, e⟩ := azim_eq_zero_imp (hW.2.1 a ha) hcol hz
      rw [sub_zero, sub_zero, sub_zero] at e
      have hhn : 0 ≤ hh := by
        by_contra hneg'
        have hneg : hh < 0 := not_le.1 hneg'
        have hav : (a, v) ∈ dartsOfHyp E V :=
          Or.inl (by show {a, v} ∈ E; rw [pair_comm]; exact ha)
        obtain ⟨hv', hns', -, -⟩ := dart_facts hfan hfs hav
        obtain ⟨s1, s2, -⟩ := azimCycle_spec (fan_cyclicAt hfan a) hv' hns'
        have s2' : {a, azimCycle (EE a E) 0 a v} ∈ E := s2
        have hout := havoid _ s2' (by
          rintro (hx | hx)
          · exact hva hx
          · exact s1 (mem_singleton_iff.1 hx).symm) a (node_mem_cone hfan s2' (by simp))
        rw [mem_rcone] at hout hq
        have hout' := not_lt.1 hout
        have hn : ρ * ‖a‖ ≤ ‖q‖ + -hh * ‖v‖ := by
          have e2 : ρ • a = q + (-hh) • v := by rw [e]; module
          calc ρ * ‖a‖ = ‖ρ • a‖ := by rw [norm_smul, Real.norm_of_nonneg hρ.le]
            _ ≤ ‖q‖ + ‖(-hh) • v‖ := by rw [e2]; exact norm_add_le _ _
            _ = ‖q‖ + -hh * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        have hi : inner ℝ q v = ρ * inner ℝ a v + hh * ‖v‖ ^ 2 := by
          rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq]
        rw [hi] at hq
        have f1 : ρ * inner ℝ a v ≤ ρ * (‖a‖ * ‖v‖ * eps) :=
          mul_le_mul_of_nonneg_left hout' hρ.le
        have f2 : (ρ * ‖a‖ + hh * ‖v‖) * (‖v‖ * eps) ≤ ‖q‖ * (‖v‖ * eps) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have f3 : hh * ‖v‖ ^ 2 * (1 - eps) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _)) (by linarith)
        nlinarith [f1, f2, f3, hq]
      exact Or.inr ⟨(ne_of_not_collinear' hcol).symm, (v, a), hSa,
        (affGe_pair_iff h0v h0a hva).2 ⟨hh, ρ, hhn, hρ.le, by rw [e]; module⟩⟩
    · have hqw : q ∈ wDartFan 0 V E v a := by
        rw [dart_wedge hfan hfs hda]; exact ⟨hcol, hp1, hp2⟩
      exact Or.inl ⟨(v, a), hSa, rw_subset_leads hfan hfs hda h0 h1 havoid ⟨hqw, hq⟩⟩

theorem region_open (hfan : FAN 0 V E) (hfs : fullySurrounded V E) (hS : DartClosed V E S) :
    IsOpen (region V E S) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p (⟨d, hd, hp⟩ | ⟨hp0, ⟨v, u⟩, hd, hp⟩)
  · exact ⟨_, fun z hz => Or.inl ⟨d, hd, hz⟩,
      comp_isOpen hfan (leads_spec hfan hfs (hS.1 hd)).1, hp⟩
  · obtain ⟨-, -, -, h0v, h0u, hvu⟩ := dart_edge hfan hfs (hS.1 hd)
    obtain ⟨α, β, hα, hβ, rfl⟩ := (affGe_pair_iff h0v h0u hvu).1 hp
    rcases hα.lt_or_eq with hα' | hα'
    · rcases hβ.lt_or_eq with hβ' | hβ'
      · exact nbhd_interior hfan hfs hS hd hα' hβ'
      · rw [← hβ', zero_smul, add_zero]
        exact nbhd_node hfan hfs hS hd hα'
    · have hβ' : 0 < β := by
        rcases hβ.lt_or_eq with h | h
        · exact h
        · exfalso; apply hp0; rw [← hα', ← h]; simp
      rw [← hα', zero_smul, zero_add]
      exact nbhd_node hfan hfs hS (closed_swap hS hd) hβ'

/-! ### The theorems -/

/-- `WGVWSKE`: the hypermap of a conforming fan is connected. -/
theorem connected_of_conforming (hfan : FAN 0 V E) (hconf : conforming V E) :
    (hypermapOfFan V E).numberOfComponents = 1 := by
  have hfs := hconf.1
  rw [hypermapOfFan_eq hfan]
  obtain ⟨hdart, hedge, hnode, hface⟩ := ELMS_OF_HYPERMAP_HYP hfan (x := 0)
  obtain ⟨-, hpe, hpn, hpf, hcomp⟩ := HYP_is_hypermap hfan
  obtain ⟨H, hH⟩ : ∃ H, H = hypermapOf (HYP 0 V E) := ⟨_, rfl⟩
  rw [← hH] at hdart hedge hnode hface ⊢
  have hstepE : ∀ {x y}, H.isInComponent x y → H.isInComponent x (eeOfHyp 0 V E y) :=
    fun h => H.inComponent_step h (Or.inl (by rw [hedge]))
  have hstepN : ∀ {x y}, H.isInComponent x y → H.isInComponent x (nnOfHyp 0 V E y) :=
    fun h => H.inComponent_step h (Or.inr (Or.inl (by rw [hnode])))
  have hstepF : ∀ {x y}, H.isInComponent x y → H.isInComponent x (ffOfHyp 0 V E y) :=
    fun h => H.inComponent_step h (Or.inr (Or.inr (by rw [hface])))
  have hsub : ∀ x ∈ dartsOfHyp E V, H.combComponent x ⊆ dartsOfHyp E V := by
    rintro x hx y ⟨p, n, h0, rfl, hp⟩
    have hall : ∀ m, H.isPath p m → p m ∈ dartsOfHyp E V := by
      intro m
      induction m with
      | zero => intro _; rw [h0]; exact hx
      | succ m ih =>
        intro hp'
        simp only [Hypermap.isPath] at hp'
        have := ih hp'.1
        rcases hp'.2 with h2 | h2 | h2 <;> rw [h2]
        · rw [hedge]; exact iterate_orbit hpe 1 this
        · rw [hnode]; exact iterate_orbit hpn 1 this
        · rw [hface]; exact iterate_orbit hpf 1 this
    exact hall n hp
  have hclosed : ∀ x ∈ dartsOfHyp E V, DartClosed V E (H.combComponent x) := fun x hx =>
    ⟨hsub x hx, fun d hd => hstepE hd, fun d hd => hstepN hd, fun d hd => hstepF hd⟩
  have hself : ∀ x, x ∈ H.combComponent x := fun x =>
    ⟨fun _ => x, 0, rfl, rfl, by simp [Hypermap.isPath]⟩
  have hpoint : ∀ {T : Set (Space × Space)}, DartClosed V E T → ∀ d ∈ T,
      (({0}ᶜ : Set Space) ∩ region V E T).Nonempty := by
    rintro T hT ⟨a, b⟩ hd
    obtain ⟨he, -, -, h0a, -, -⟩ := dart_edge hfan hfs (hT.1 hd)
    exact ⟨a, h0a.symm, Or.inr ⟨h0a.symm, (a, b), hd, node_mem_cone hfan he (by simp)⟩⟩
  have key : ∀ x ∈ dartsOfHyp E V, ∀ y ∈ dartsOfHyp E V, y ∈ H.combComponent x := by
    intro x hx y hy
    by_contra hny
    have hS := hclosed x hx
    have hS' : DartClosed V E (dartsOfHyp E V \ H.combComponent x) := by
      refine ⟨diff_subset, fun d hd => ⟨iterate_orbit hpe 1 hd.1, fun hc => hd.2 ?_⟩,
        fun d hd => ⟨iterate_orbit hpn 1 hd.1, fun hc => hd.2 ?_⟩,
        fun d hd => ⟨iterate_orbit hpf 1 hd.1, fun hc => hd.2 ?_⟩⟩
      · have := hS.2.1 _ hc
        rwa [ee_ee] at this
      · have := hS.2.2.2 _ (hS.2.1 _ hc)
        rwa [ff_ee_nn hfan] at this
      · have := hS.2.1 _ (hS.2.2.1 _ hc)
        rwa [show eeOfHyp 0 V E (nnOfHyp 0 V E (ffOfHyp 0 V E d)) = d from congrFun hcomp d]
          at this
    have hrank : 1 < Module.rank ℝ Space := by
      rw [← Module.finrank_eq_rank, finrank_space]
      exact_mod_cast (by norm_num : (1 : ℕ) < 3)
    have hX : IsPreconnected ({0}ᶜ : Set Space) :=
      (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected
    obtain ⟨p, -, hpU, hpW⟩ := hX _ _ (region_open hfan hfs hS) (region_open hfan hfs hS')
      (by
        intro p hp
        obtain ⟨d, hd, h⟩ := cover hfan hconf p
        by_cases hdS : d ∈ H.combComponent x
        · rcases h with h | h
          · exact Or.inl (Or.inl ⟨d, hdS, h⟩)
          · exact Or.inl (Or.inr ⟨hp, d, hdS, h⟩)
        · rcases h with h | h
          · exact Or.inr (Or.inl ⟨d, ⟨hd, hdS⟩, h⟩)
          · exact Or.inr (Or.inr ⟨hp, d, ⟨hd, hdS⟩, h⟩))
      (hpoint hS x (hself x)) (hpoint hS' y ⟨hy, hny⟩)
    exact region_disjoint hfan hconf hS hS' (fun d hd hd' => hd'.2 hd) hpU hpW
  obtain ⟨v, hv⟩ : V.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hfan.2.2.1.2 (by rw [h])
  obtain ⟨x0, hx0⟩ : (dartsOfHyp E V).Nonempty := by
    by_cases h : EE v E = ∅
    · exact ⟨(v, v), Or.inr ⟨rfl, hv, h⟩⟩
    · obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 h
      exact ⟨(v, u), Or.inl hu⟩
  have hall : ∀ x ∈ dartsOfHyp E V, H.combComponent x = dartsOfHyp E V := fun x hx =>
    Subset.antisymm (hsub x hx) (fun y hy => key x hx y hy)
  have hset : H.setOfComponents = {dartsOfHyp E V} := by
    unfold Hypermap.setOfComponents Hypermap.setPartComponents
    rw [hdart]
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hall x hx
    · intro hc
      rw [mem_singleton_iff.1 hc]
      exact ⟨x0, hx0, (hall x0 hx0).symm⟩
  unfold Hypermap.numberOfComponents
  rw [hset, ncard_singleton]

/-- `GGRLKHP`: the hypermap of a conforming fan is planar. -/
theorem GGRLKHP (hfan : FAN 0 V E) (hconf : conforming V E) : (hypermapOfFan V E).Planar :=
  planar_of_conforming_of_connected hfan hconf (connected_of_conforming hfan hconf)

end

end Kepler.Sample
