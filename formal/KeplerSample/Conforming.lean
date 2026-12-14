/-
Sample port, first part: towards Flyspeck's `GGRLKHP` (`fan/Conforming.hl` line 17007),
"the hypermap of a conforming fan is planar".

This file has

* the definitions of `fan/fan_defs.hl` that state the theorem for darts as pairs:
  `sigma_fan`, `hypermap_of_fan`, the sets `xfan`, `yfan`, the wedges and cones at a dart,
  `dart_leads_into1`, `dartset_leads_into`, `sol`, and the conditions of `conforming`;
* `hypermapOfFan_eq`: for a fan, `hypermap_of_fan (V,E)` is the hypermap of `HYP (vec 0,V,E)`
  of `FanHypermap.lean` (in Flyspeck the two are related by `fan_hypermaps_iso` and by lemmas
  on `azim_cycle`);
* `card_dart_eq_two_mul_edges`: in a fully surrounded fan an edge of the hypermap has two darts
  (`CARD_EDGE_SET_FAN`, `REP_CARD_EDGE_SET_FAN`);
* `planar_of_counts`, the arithmetic at the end of `GGRLKHP`, and
  `planar_of_conforming_of`, which states what is left: that the hypermap is connected
  (`WGVWSKE`) and that `2 F + 2 N = D + 4` (`SUM_CARD_FACE_NODE_DART_FAN`).

HOL Light's `measurable` is "Lebesgue measurable of finite measure", and `connected_component`
is spelled out as in `Multivariate/topology.ml`.  The components `y` and `w1` of the 4-tuples
in `w_dart_fan` and `rw_dart_fan` are not used there and are left out.
-/
import KeplerSample.FanHypermap

namespace Kepler.Sample
open Set Function Real MeasureTheory

/-! ### The hypermap of a fan, with darts as pairs (`fan/fan_defs.hl`) -/

/-- `set_of_edge v V E`. -/
def setOfEdge (v : Space) (V : Set Space) (E : Set (Set Space)) : Set Space :=
  {w | {v, w} ∈ E ∧ w ∈ V}

open Classical in
/-- `sigma_fan x V E v u`. -/
noncomputable def sigmaFan (x : Space) (V : Set Space) (E : Set (Set Space)) (v u : Space) :
    Space :=
  if setOfEdge v V E = {u} then u
  else Classical.epsilon fun w => w ∈ setOfEdge v V E ∧ w ≠ u ∧
    ∀ w1, w1 ∈ setOfEdge v V E ∧ w1 ≠ u → azim x v u w ≤ azim x v u w1

open Classical in
/-- `extension_sigma_fan x V E v u`. -/
noncomputable def extensionSigmaFan (x : Space) (V : Set Space) (E : Set (Set Space))
    (v u : Space) : Space :=
  if u ∉ setOfEdge v V E then u else sigmaFan x V E v u

/-- HOL Light's `inverse f = \y. @x. f x = y`. -/
noncomputable def inverseFn {α : Type*} [Nonempty α] (f : α → α) (y : α) : α :=
  Classical.epsilon fun x => f x = y

/-- `inverse_sigma_fan x V E v`. -/
noncomputable def inverseSigmaFan (x : Space) (V : Set Space) (E : Set (Set Space)) (v : Space) :
    Space → Space :=
  inverseFn (extensionSigmaFan x V E v)

/-- `dart1_of_fan (V,E)`. -/
def dart1OfFan (E : Set (Set Space)) : Set (Space × Space) := {p | {p.1, p.2} ∈ E}

/-- `dart_of_fan (V,E)`. -/
def dartOfFan (V : Set Space) (E : Set (Set Space)) : Set (Space × Space) :=
  {p | p.1 = p.2 ∧ p.1 ∈ V ∧ setOfEdge p.1 V E = ∅} ∪ dart1OfFan E

/-- `e_fan_pair (V,E)`. -/
def eFanPair (p : Space × Space) : Space × Space := (p.2, p.1)

/-- `n_fan_pair (V,E)`. -/
noncomputable def nFanPair (V : Set Space) (E : Set (Set Space)) (p : Space × Space) :
    Space × Space :=
  (p.1, sigmaFan 0 V E p.1 p.2)

/-- `f_fan_pair (V,E)`. -/
noncomputable def fFanPair (V : Set Space) (E : Set (Set Space)) (p : Space × Space) :
    Space × Space :=
  (p.2, inverseSigmaFan 0 V E p.2 p.1)

/-- `hypermap_of_fan (V,E)`. -/
noncomputable def hypermapOfFan (V : Set Space) (E : Set (Set Space)) :
    Hypermap (Space × Space) :=
  hypermapOf (dartOfFan V E, res eFanPair (dart1OfFan E), res (nFanPair V E) (dart1OfFan E),
    res (fFanPair V E) (dart1OfFan E))

/-! ### The complement of a fan and the regions at a dart -/

/-- `xfan (x,V,E)`. -/
def xfan (x : Space) (E : Set (Set Space)) : Set Space := {v | ∃ e ∈ E, v ∈ affGe {x} e}

/-- `yfan (x,V,E)`. -/
def yfan (x : Space) (E : Set (Set Space)) : Set Space := univ \ xfan x E

/-- HOL Light's `wedge v0 v1 w1 w2`. -/
def wedge (v0 v1 w1 w2 : Space) : Set Space :=
  {y | ¬ Collinear ℝ {v0, v1, y} ∧ 0 < azim v0 v1 w1 y ∧ azim v0 v1 w1 y < azim v0 v1 w1 w2}

open Classical in
/-- `w_dart_fan x V E (y,v,w,w1)`. -/
noncomputable def wDartFan (x : Space) (V : Set Space) (E : Set (Set Space)) (v w : Space) :
    Set Space :=
  if 1 < (setOfEdge v V E).ncard then wedge x v w (sigmaFan x V E v w)
  else if setOfEdge v V E = {w} then univ \ affsign (fun r => 0 ≤ r) {x, v} {w}
  else if setOfEdge v V E = ∅ then univ \ (affineSpan ℝ {x, v} : Set Space)
  else ∅

open Classical in
/-- `azim_fan x V E v w`. -/
noncomputable def azimFan (x : Space) (V : Set Space) (E : Set (Set Space)) (v w : Space) : ℝ :=
  if 1 < (setOfEdge v V E).ncard then azim x v w (sigmaFan x V E v w) else 2 * π

open Classical in
/-- `azim_dart (V,E) (v,w)`. -/
noncomputable def azimDart (V : Set Space) (E : Set (Set Space)) (p : Space × Space) : ℝ :=
  if p.1 = p.2 then 2 * π else azimFan 0 V E p.1 p.2

/-- `rcone_fan x v h`. -/
def rconeFan (x v : Space) (h : ℝ) : Set Space :=
  {y | inner ℝ (y - x) (v - x) > dist y x * dist v x * h}

/-- `rw_dart_fan x V E (y,v,w,w1) h`. -/
noncomputable def rwDartFan (x : Space) (V : Set Space) (E : Set (Set Space)) (v w : Space)
    (h : ℝ) : Set Space :=
  wDartFan x V E v w ∩ rconeFan x v h

/-- HOL Light's `connected_component s x`. -/
def connComp (s : Set Space) (x : Space) : Set Space :=
  {y | ∃ t, IsPreconnected t ∧ t ⊆ s ∧ x ∈ t ∧ y ∈ t}

/-- `topological_component_yfan (x,V,E)`. -/
def topologicalComponentYfan (x : Space) (E : Set (Set Space)) : Set (Set Space) :=
  {s | ∃ y ∈ yfan x E, s = connComp (yfan x E) y}

/-- `dart_leads_into1 (x,V,E) (v,u)`. -/
noncomputable def dartLeadsInto1 (x : Space) (V : Set Space) (E : Set (Set Space))
    (p : Space × Space) : Set Space :=
  Classical.epsilon fun s => s ∈ topologicalComponentYfan x E ∧
    ∃ eps : ℝ, eps < 1 ∧ rwDartFan x V E p.1 p.2 eps ⊆ s

/-- `dartset_leads_into (x,V,E) ds`. -/
noncomputable def dartsetLeadsInto (x : Space) (V : Set Space) (E : Set (Set Space))
    (ds : Set (Space × Space)) : Set Space :=
  Classical.epsilon fun s => ∀ y ∈ ds, s = dartLeadsInto1 x V E y

/-- `fully_surrounded (V,E)`. -/
def fullySurrounded (V : Set Space) (E : Set (Set Space)) : Prop :=
  ∀ p ∈ dartOfFan V E, azimDart V E p < π

/-! ### Solid angles (`general/sphere.hl`, `volume/vol1.hl`) -/

/-- `radial r x C`. -/
def radial (r : ℝ) (x : Space) (C : Set Space) : Prop :=
  C ⊆ Metric.ball x r ∧ ∀ u, x + u ∈ C → ∀ t : ℝ, t > 0 → t * ‖u‖ < r → x + t • u ∈ C

/-- `eventually_radial x C`. -/
def eventuallyRadial (x : Space) (C : Set Space) : Prop :=
  ∃ r, r > 0 ∧ radial r x (C ∩ Metric.ball x r)

/-- HOL Light's `measurable`: Lebesgue measurable, of finite measure. -/
def HolMeasurable (s : Set Space) : Prop := NullMeasurableSet s volume ∧ volume s ≠ ⊤

/-- HOL Light's `measure`, Flyspeck's `vol`. -/
noncomputable def holVol (s : Set Space) : ℝ := (volume s).toReal

/-- `sol x C`, the solid angle, defined in Flyspeck by `new_specification`. -/
noncomputable def sol : Space → Set Space → ℝ :=
  Classical.epsilon fun s : Space → Set Space → ℝ => ∀ x C r, r > 0 →
    HolMeasurable (C ∩ Metric.ball x r) → radial r x (C ∩ Metric.ball x r) →
    s x C = 3 * holVol (C ∩ Metric.ball x r) / r ^ 3

/-! ### Conforming fans -/

/-- `conforming_bijection (V,E)`. -/
def conformingBijection (V : Set Space) (E : Set (Set Space)) : Prop :=
  ∀ s ∈ topologicalComponentYfan 0 E,
    ∃! f, f ∈ (hypermapOfFan V E).faceSet ∧ s = dartsetLeadsInto 0 V E f

/-- `conforming_half_space (V,E)`. -/
def conformingHalfSpace (V : Set Space) (E : Set (Set Space)) : Prop :=
  ∀ f ∈ (hypermapOfFan V E).faceSet, dartsetLeadsInto 0 V E f =
    ⋂₀ {s | ∃ p ∈ f, s = affGt {0, p.1, (fFanPair V E p).1} {(inverseFn (fFanPair V E) p).1}}

/-- `conforming_solid_angle (V,E)`. -/
def conformingSolidAngle (V : Set Space) (E : Set (Set Space)) : Prop :=
  ∀ f ∈ (hypermapOfFan V E).faceSet,
    (∀ r : ℝ, HolMeasurable (Metric.ball 0 r ∩ dartsetLeadsInto 0 V E f)) ∧
      eventuallyRadial 0 (dartsetLeadsInto 0 V E f) ∧
      sol 0 (dartsetLeadsInto 0 V E f) = 2 * π + ∑ᶠ p ∈ f, (azimDart V E p - π)

/-- `conforming_diagonal (V,E)`. -/
def conformingDiagonal (V : Set Space) (E : Set (Set Space)) : Prop :=
  ∀ f ∈ (hypermapOfFan V E).faceSet, ∀ p ∈ f, ∀ q ∈ f, p ≠ q →
    ¬ Collinear ℝ {0, p.1, q.1} ∧
      (q = fFanPair V E p ∨ p = fFanPair V E q ∨
        affGt {0} {p.1, q.1} ⊆ dartsetLeadsInto 0 V E f)

/-- `conforming (V,E)`. -/
def conforming (V : Set Space) (E : Set (Set Space)) : Prop :=
  fullySurrounded V E ∧ conformingBijection V E ∧ conformingHalfSpace V E ∧
    conformingSolidAngle V E ∧ conformingDiagonal V E

/-! ### `hypermap_of_fan` is the hypermap of `HYP` -/

section
variable {x : Space} {V : Set Space} {E : Set (Set Space)}

theorem setOfEdge_eq (hfan : FAN x V E) (v : Space) : setOfEdge v V E = EE v E := by
  ext w
  exact ⟨fun h => h.1, fun h => ⟨h, hfan.1 ⟨{v, w}, h, by simp⟩⟩⟩

/-- In a fan, `sigma_fan` is `azim_cycle` on the edges at a node. -/
theorem sigmaFan_eq (hfan : FAN x V E) {v u : Space} (hu : u ∈ EE v E) :
    sigmaFan x V E v u = azimCycle (EE v E) x v u := by
  have hW := fan_cyclicAt hfan v
  unfold sigmaFan
  simp only [setOfEdge_eq hfan]
  by_cases h1 : EE v E = {u}
  · simp only [h1, ↓reduceIte]
    exact (azimCycle_of_subset Subset.rfl).symm
  · have hns : ¬ EE v E ⊆ {u} := fun h => h1 (Subset.antisymm h (singleton_subset_iff.2 hu))
    obtain ⟨s1, s2, s3⟩ := azimCycle_spec hW hu hns
    simp only [h1, ↓reduceIte]
    have hs := Classical.epsilon_spec (p := fun w => w ∈ EE v E ∧ w ≠ u ∧
      ∀ w1, w1 ∈ EE v E ∧ w1 ≠ u → azim x v u w ≤ azim x v u w1)
      ⟨_, s2, s1, fun w1 h => s3 w1 h.1 h.2⟩
    obtain ⟨t2, t1, t3⟩ := hs
    obtain ⟨-, hcol, hinj⟩ := hW
    apply hinj _ t2 _ s2
    exact azim_eq_zero_of_eq (hcol u hu) (hcol _ t2) (hcol _ s2)
      (le_antisymm (t3 _ ⟨s2, s1⟩) (s3 _ t2 t1))

theorem dartOfFan_eq (hfan : FAN x V E) : dartOfFan V E = dartsOfHyp E V := by
  unfold dartOfFan dartsOfHyp selfPairs
  simp only [setOfEdge_eq hfan]
  exact union_comm _ _

theorem res_eFanPair_eq : res eFanPair (dart1OfFan E) = eeOfHyp x V E := by
  funext p
  obtain ⟨v, u⟩ := p
  unfold res eeOfHyp
  by_cases ho : (v, u) ∈ dart1OfFan E
  · have hd : (v, u) ∈ dartsOfHyp E V := Or.inl ho
    simp only [ho, hd, ↓reduceIte]; rfl
  · by_cases hd : (v, u) ∈ dartsOfHyp E V
    · rcases hd with h | ⟨h1, h2, h3⟩
      · exact absurd h ho
      · have h1' : v = u := h1
        subst h1'
        have hd : (v, v) ∈ dartsOfHyp E V := Or.inr ⟨rfl, h2, h3⟩
        simp only [ho, hd, ↓reduceIte]
    · simp only [ho, hd, ↓reduceIte]

theorem res_nFanPair_eq (hfan : FAN x V E) (hx : x = 0) :
    res (nFanPair V E) (dart1OfFan E) = nnOfHyp x V E := by
  subst hx
  funext p
  obtain ⟨v, u⟩ := p
  unfold res nnOfHyp
  by_cases ho : (v, u) ∈ dart1OfFan E
  · have hd : (v, u) ∈ dartsOfHyp E V := Or.inl ho
    simp only [ho, hd, ↓reduceIte]
    unfold nFanPair
    rw [sigmaFan_eq hfan ho]
  · by_cases hd : (v, u) ∈ dartsOfHyp E V
    · rcases hd with h | ⟨h1, h2, h3⟩
      · exact absurd h ho
      · have h1' : v = u := h1
        subst h1'
        have hd : (v, v) ∈ dartsOfHyp E V := Or.inr ⟨rfl, h2, h3⟩
        have h3' : EE v E = ∅ := h3
        simp only [ho, hd, ↓reduceIte, h3']
        rw [azimCycle_of_subset (empty_subset _)]
    · simp only [ho, hd, ↓reduceIte]

theorem res_fFanPair_eq (hfan : FAN x V E) (hx : x = 0) :
    res (fFanPair V E) (dart1OfFan E) = ffOfHyp x V E := by
  subst hx
  funext p
  obtain ⟨v, u⟩ := p
  by_cases ho : (v, u) ∈ dart1OfFan E
  · have ho' : {v, u} ∈ E := ho
    have hvu : v ∈ EE u E := by show {u, v} ∈ E; rw [pair_comm]; exact ho
    have hb := BIJ_AZIM_CYCLE_EE hfan u
    obtain ⟨y0, hy0, hy0v⟩ := hb.surjOn hvu
    have hs := Classical.epsilon_spec
      (p := fun y => y ∈ EE u E ∧ azimCycle (EE u E) 0 u y = v) ⟨y0, hy0, hy0v⟩
    have hext : ∀ y, y ∈ EE u E → extensionSigmaFan 0 V E u y = azimCycle (EE u E) 0 u y := by
      intro y hy
      unfold extensionSigmaFan
      rw [setOfEdge_eq hfan]
      simp only [hy, not_true_eq_false, ↓reduceIte]
      exact sigmaFan_eq hfan hy
    have hextn : ∀ y, y ∉ EE u E → extensionSigmaFan 0 V E u y = y := by
      intro y hy
      unfold extensionSigmaFan
      rw [setOfEdge_eq hfan]
      simp only [hy, not_false_eq_true, ↓reduceIte]
    have hr := Classical.epsilon_spec (p := fun y => extensionSigmaFan 0 V E u y = v)
      ⟨y0, by rw [hext y0 hy0, hy0v]⟩
    have hrW : (Classical.epsilon fun y => extensionSigmaFan 0 V E u y = v) ∈ EE u E := by
      by_contra hc
      have := hextn _ hc
      rw [hr] at this
      exact hc (this ▸ hvu)
    have hr' := hr
    rw [hext _ hrW] at hr'
    have e1 := hb.injOn hrW hy0 (hr'.trans hy0v.symm)
    have e2 := hb.injOn hs.1 hy0 (hs.2.trans hy0v.symm)
    rw [ff_ord ho']
    unfold res
    simp only [ho, ↓reduceIte]
    unfold fFanPair inverseSigmaFan inverseFn
    show (u, _) = (u, _)
    rw [e1, e2]
  · unfold res ffOfHyp
    by_cases hd : (v, u) ∈ dartsOfHyp E V
    · rcases hd with h | ⟨h1, h2, h3⟩
      · exact absurd h ho
      · have h1' : v = u := h1
        subst h1'
        have hd : (v, v) ∈ dartsOfHyp E V := Or.inr ⟨rfl, h2, h3⟩
        have h3' : EE v E = ∅ := h3
        simp only [ho, hd, ↓reduceIte, h3', ivsAzimCycle]
    · simp only [ho, hd, ↓reduceIte]

/-- For a fan, `hypermap_of_fan (V,E)` is the hypermap of `HYP (vec 0,V,E)`. -/
theorem hypermapOfFan_eq (hfan : FAN 0 V E) : hypermapOfFan V E = hypermapOf (HYP 0 V E) := by
  unfold hypermapOfFan HYP
  rw [dartOfFan_eq hfan, res_eFanPair_eq (x := 0) (V := V), res_nFanPair_eq hfan rfl,
    res_fFanPair_eq hfan rfl]

end

/-! ### Counting -/

section
variable {α : Type*}

theorem orbitMap_of_involutive {f : α → α} {d : α} (h : f (f d) = d) :
    orbitMap f d = {d, f d} := by
  ext y
  constructor
  · rintro ⟨n, -, rfl⟩
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      rcases ih with ih | ih
      · rw [ih]; exact Or.inr rfl
      · have ih' : f^[n] d = f d := ih
        rw [ih', h]; exact Or.inl rfl
  · rintro (rfl | hy)
    · exact ⟨0, le_rfl, rfl⟩
    · exact ⟨1, Nat.zero_le _, hy⟩

/-- If the edge map is an involution without fixed darts, there are twice as many darts as
edges. -/
theorem card_dart_eq_two_mul_edges_of (H : Hypermap α)
    (h : ∀ d ∈ H.dart, H.edgeMap (H.edgeMap d) = d ∧ H.edgeMap d ≠ d) :
    H.dart.ncard = 2 * H.numberOfEdges := by
  classical
  have hfin := H.finite_dart
  set D := hfin.toFinset with hD
  have hmemD : ∀ d, d ∈ D ↔ d ∈ H.dart := fun d => hfin.mem_toFinset
  have hmaps : ∀ d ∈ H.dart, H.edgeMap d ∈ H.dart := by
    intro d hd
    by_contra hc
    have := H.edge_permutes.1 _ hc
    exact (h d hd).2 (this.symm.trans (h d hd).1)
  have hT : H.edgeSet = ↑(D.image (orbitMap H.edgeMap)) := by
    ext o
    simp only [Hypermap.edgeSet, setOfOrbits, Finset.coe_image, mem_image, Finset.mem_coe, hmemD]
    constructor
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, rfl⟩
  have hfib : ∀ b ∈ D.image (orbitMap H.edgeMap),
      (D.filter fun d => orbitMap H.edgeMap d = b).card = 2 := by
    intro b hb
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hb
    have hd' := (hmemD d).1 hd
    have : (D.filter fun d' => orbitMap H.edgeMap d' = orbitMap H.edgeMap d) =
        {d, H.edgeMap d} := by
      ext d'
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmemD]
      constructor
      · rintro ⟨hd1, he⟩
        have : d' ∈ orbitMap H.edgeMap d := by
          rw [← he]; exact ⟨0, le_rfl, rfl⟩
        rw [orbitMap_of_involutive (h d hd').1] at this
        exact this
      · rintro (rfl | rfl)
        · exact ⟨hd', rfl⟩
        · refine ⟨hmaps d hd', ?_⟩
          rw [orbitMap_of_involutive (h d hd').1,
            orbitMap_of_involutive (h _ (hmaps d hd')).1, (h d hd').1, pair_comm]
    rw [this, Finset.card_pair (h d hd').2.symm]
  have hcard : D.card = ∑ b ∈ D.image (orbitMap H.edgeMap),
      (D.filter fun d => orbitMap H.edgeMap d = b).card :=
    Finset.card_eq_sum_card_fiberwise fun d hd => Finset.mem_image_of_mem _ hd
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hcard
  unfold Hypermap.numberOfEdges
  rw [hT, ncard_coe_finset, ncard_eq_toFinset_card _ hfin, ← hD, hcard, mul_comm]

/-- The arithmetic at the end of `GGRLKHP`. -/
theorem planar_of_counts (H : Hypermap α) (hE : H.dart.ncard = 2 * H.numberOfEdges)
    (hc : H.numberOfComponents = 1)
    (h4 : 2 * H.numberOfFaces + 2 * H.numberOfNodes = H.dart.ncard + 4) : H.Planar := by
  unfold Hypermap.Planar
  omega

end

section
variable {V : Set Space} {E : Set (Set Space)}

/-- `REP_CARD_EDGE_SET_FAN`: in a fully surrounded fan there are twice as many darts as
edges. -/
theorem card_dart_eq_two_mul_edges (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    (hypermapOfFan V E).dart.ncard = 2 * (hypermapOfFan V E).numberOfEdges := by
  apply card_dart_eq_two_mul_edges_of
  rw [hypermapOfFan_eq hfan]
  obtain ⟨hdart, hedge, -, -⟩ := ELMS_OF_HYPERMAP_HYP hfan
  rw [hdart, hedge]
  rintro ⟨v, u⟩ hd
  refine ⟨ee_ee _, ?_⟩
  have hlt := hfs (v, u) (by rw [dartOfFan_eq hfan]; exact hd)
  have hvu : v ≠ u := by
    rintro rfl
    unfold azimDart at hlt
    simp only [↓reduceIte] at hlt
    linarith [pi_pos]
  have ho : {v, u} ∈ E := by
    rcases hd with ho | ⟨h1, -, -⟩
    · exact ho
    · exact absurd h1 hvu
  have hd' : (v, u) ∈ dartsOfHyp E V := Or.inl ho
  unfold eeOfHyp
  simp only [hd', ↓reduceIte]
  intro he
  exact hvu (congrArg Prod.snd he)

/-- What is left of `GGRLKHP` after this file: a conforming fan has a planar hypermap, given
that the hypermap is connected (`WGVWSKE`) and the count of
`SUM_CARD_FACE_NODE_DART_FAN`. -/
theorem planar_of_conforming_of (hfan : FAN 0 V E) (hconf : conforming V E)
    (hconn : (hypermapOfFan V E).numberOfComponents = 1)
    (h4 : 2 * (hypermapOfFan V E).numberOfFaces + 2 * (hypermapOfFan V E).numberOfNodes =
      (hypermapOfFan V E).dart.ncard + 4) : (hypermapOfFan V E).Planar :=
  planar_of_counts _ (card_dart_eq_two_mul_edges hfan hconf.1) hconn h4

end

end Kepler.Sample
