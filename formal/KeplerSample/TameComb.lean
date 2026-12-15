/-
Sample port of Flyspeck's `tame/JGTDEBU.hl`, `JGTDEBU1` to `JGTDEBU7`: the combinatorial
conditions `tame_1`, `tame_2`, `tame_3`, `tame_4`, `tame_5a` of a tame hypermap
(`tame/tame_defs.hl`), for the hypermap of the standard fan of a contravening packing.

* `PLAIN_HYPERMAP_OF_FAN'`, `HYPERMAP_OF_FAN_NO_LOOPS`, `HYPERMAP_OF_FAN_NO_DOUBLE_JOINTS`:
  for every fan;
* `HYPERMAP_OF_FAN_EDGE_NONDEGENERATE`, `HYPERMAP_OF_FAN_SIMPLE`,
  `HYPERMAP_OF_FAN_CONNECTED`: for a fully surrounded fan.  A node and a face meet in one dart
  because a face is convex (`face_convex`), and the hypermap is connected because the fan is
  conforming (`PIIJBJK`).
-/
import KeplerSample.FaceSolid

namespace Kepler.Sample
open Set Function

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-! ### Definitions (`hypermap/hypermap.hl`, `tame/tame_defs.hl`) -/

namespace Hypermap
variable {α : Type*} (H : Hypermap α)

/-- `connected_hypermap H`. -/
def Connected : Prop := H.numberOfComponents = 1

/-- `no_loops H`. -/
def NoLoops : Prop := ∀ x y, x ∈ H.edge y ∧ x ∈ H.node y → x = y

/-- `is_no_double_joins H`. -/
def IsNoDoubleJoins : Prop :=
  ∀ x y, x ∈ H.dart ∧ y ∈ H.node x ∧ H.edgeMap y ∈ H.node (H.edgeMap x) → x = y

/-- `tame_1 H`. -/
def Tame1 : Prop := H.Plain ∧ H.Planar

/-- `tame_2 H`. -/
def Tame2 : Prop := H.Connected ∧ H.Simple

/-- `tame_3 H`. -/
def Tame3 : Prop := H.IsEdgeNondegenerate

/-- `tame_4 H`. -/
def Tame4 : Prop := H.NoLoops

/-- `tame_5a H`. -/
def Tame5a : Prop := H.IsNoDoubleJoins

end Hypermap

variable {V : Set Space} {E : Set (Set Space)}

/-! ### The maps of the hypermap of a fan -/

theorem fan_elms (hfan : FAN 0 V E) :
    (hypermapOfFan V E).dart = dartsOfHyp E V ∧
      (hypermapOfFan V E).edgeMap = eeOfHyp 0 V E ∧
      (hypermapOfFan V E).nodeMap = nnOfHyp 0 V E ∧
      (hypermapOfFan V E).faceMap = ffOfHyp 0 V E := by
  rw [hypermapOfFan_eq hfan]
  exact ELMS_OF_HYPERMAP_HYP hfan

theorem nn_fst (p : Space × Space) : (nnOfHyp 0 V E p).1 = p.1 := by
  unfold nnOfHyp
  split_ifs <;> rfl

/-- The darts of a node have the same first point. -/
theorem node_orbit_fst {x y : Space × Space} (h : y ∈ orbitMap (nnOfHyp 0 V E) x) :
    y.1 = x.1 := by
  obtain ⟨n, -, rfl⟩ := h
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', nn_fst, ih]

theorem ee_not_dart {p : Space × Space} (hp : p ∉ dartsOfHyp E V) : eeOfHyp 0 V E p = p := by
  unfold eeOfHyp
  simp only [hp, ↓reduceIte]

theorem ff_fst {p : Space × Space} (hp : p ∈ dartsOfHyp E V) : (ffOfHyp 0 V E p).1 = p.2 := by
  unfold ffOfHyp
  simp only [hp, ↓reduceIte]

/-! ### Fans -/

/-- `PLAIN_HYPERMAP_OF_FAN`, for `hypermap_of_fan`. -/
theorem PLAIN_HYPERMAP_OF_FAN' (hfan : FAN 0 V E) : (hypermapOfFan V E).Plain := by
  rw [hypermapOfFan_eq hfan]
  exact PLAIN_HYPERMAP_OF_FAN hfan

/-- `HYPERMAP_OF_FAN_NO_LOOPS`. -/
theorem HYPERMAP_OF_FAN_NO_LOOPS (hfan : FAN 0 V E) : (hypermapOfFan V E).NoLoops := by
  obtain ⟨-, he, hn, -⟩ := fan_elms hfan
  unfold Hypermap.NoLoops Hypermap.edge Hypermap.node
  rw [he, hn]
  rintro x y ⟨hxe, hxn⟩
  have h1 := node_orbit_fst hxn
  rw [orbitMap_of_involutive (ee_ee (x := 0) (V := V) (E := E) y)] at hxe
  rcases hxe with hxe | hxe
  · exact hxe
  · have hxe' : x = eeOfHyp 0 V E y := hxe
    by_cases hy : y ∈ dartsOfHyp E V
    · rw [ee_dart hy] at hxe'
      subst hxe'
      exact Prod.ext h1 h1.symm
    · rw [ee_not_dart hy] at hxe'
      exact hxe'

/-- `HYPERMAP_OF_FAN_NO_DOUBLE_JOINTS`. -/
theorem HYPERMAP_OF_FAN_NO_DOUBLE_JOINTS (hfan : FAN 0 V E) :
    (hypermapOfFan V E).IsNoDoubleJoins := by
  obtain ⟨hd, he, hn, -⟩ := fan_elms hfan
  obtain ⟨-, -, hpn, -, -⟩ := HYP_is_hypermap (x := 0) hfan
  unfold Hypermap.IsNoDoubleJoins Hypermap.node
  rw [hd, he, hn]
  rintro x y ⟨hx, hy, hey⟩
  have h1 := node_orbit_fst hy
  have h2 := node_orbit_fst hey
  have hyd : y ∈ dartsOfHyp E V := by
    obtain ⟨n, -, rfl⟩ := hy
    exact iterate_orbit hpn n hx
  rw [ee_dart hx, ee_dart hyd] at h2
  exact (Prod.ext h1 h2).symm

/-! ### Fully surrounded fans -/

/-- `HYPERMAP_OF_FAN_EDGE_NONDEGENERATE`. -/
theorem HYPERMAP_OF_FAN_EDGE_NONDEGENERATE (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    (hypermapOfFan V E).IsEdgeNondegenerate := by
  obtain ⟨hd, he, -, -⟩ := fan_elms hfan
  unfold Hypermap.IsEdgeNondegenerate
  rw [hd, he]
  rintro ⟨v, u⟩ hx h
  obtain ⟨-, -, -, -, -, hne⟩ := dart_edge hfan hfs hx
  rw [ee_dart hx] at h
  exact hne (congrArg Prod.fst h).symm

/-- A node and a face of a fully surrounded fan have one dart in common. -/
theorem HYPERMAP_OF_FAN_SIMPLE (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    (hypermapOfFan V E).Simple := by
  obtain ⟨hd, -, hn, hf⟩ := fan_elms hfan
  unfold Hypermap.Simple Hypermap.node Hypermap.face
  rw [hd, hn, hf]
  intro x hx
  ext y
  constructor
  · rintro ⟨hyn, hyf⟩
    have h1 := node_orbit_fst hyn
    by_contra hne
    have hne' : y ≠ x := hne
    by_cases h2 : y = ffOfHyp 0 V E x
    · obtain ⟨-, -, -, -, -, hvu⟩ := dart_edge hfan hfs (v := x.1) (u := x.2) hx
      have h3 := ff_fst hx
      rw [← h2, h1] at h3
      exact hvu h3
    · have h3 := face_convex hfan hfs (p := x) (q := y) hx hyf hne' h2
      rw [h1, show triple x.1 x.2 x.1 = 0 by tr] at h3
      exact lt_irrefl _ h3
  · intro h
    rw [mem_singleton_iff.1 h]
    exact ⟨⟨0, le_rfl, rfl⟩, ⟨0, le_rfl, rfl⟩⟩

/-- The hypermap of a fully surrounded fan is connected. -/
theorem HYPERMAP_OF_FAN_CONNECTED (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    (hypermapOfFan V E).Connected :=
  connected_of_conforming hfan (PIIJBJK hfan hfs)

/-! ### Contravening packings (`tame/JGTDEBU.hl`) -/

/-- `JGTDEBU1`. -/
theorem JGTDEBU1 (h : contravening V) : (hypermapOfFan V (ESTD V)).Planar :=
  contravening_planar h

/-- `JGTDEBU2`. -/
theorem JGTDEBU2 (h : contravening V) : (hypermapOfFan V (ESTD V)).Plain :=
  PLAIN_HYPERMAP_OF_FAN' (CONTRAVENING_FAN h)

/-- `JGTDEBU3`. -/
theorem JGTDEBU3 (h : contravening V) : (hypermapOfFan V (ESTD V)).Connected :=
  HYPERMAP_OF_FAN_CONNECTED (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h)

/-- `JGTDEBU4`. -/
theorem JGTDEBU4 (h : contravening V) : (hypermapOfFan V (ESTD V)).Simple :=
  HYPERMAP_OF_FAN_SIMPLE (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h)

/-- `JGTDEBU5`. -/
theorem JGTDEBU5 (h : contravening V) : (hypermapOfFan V (ESTD V)).IsEdgeNondegenerate :=
  HYPERMAP_OF_FAN_EDGE_NONDEGENERATE (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h)

/-- `JGTDEBU6`. -/
theorem JGTDEBU6 (h : contravening V) : (hypermapOfFan V (ESTD V)).NoLoops :=
  HYPERMAP_OF_FAN_NO_LOOPS (CONTRAVENING_FAN h)

/-- `JGTDEBU7`. -/
theorem JGTDEBU7 (h : contravening V) : (hypermapOfFan V (ESTD V)).IsNoDoubleJoins :=
  HYPERMAP_OF_FAN_NO_DOUBLE_JOINTS (CONTRAVENING_FAN h)

/-- The conditions `tame_1`, `tame_2`, `tame_3`, `tame_4`, `tame_5a` of a tame hypermap. -/
theorem contravening_tame_comb (h : contravening V) :
    (hypermapOfFan V (ESTD V)).Tame1 ∧ (hypermapOfFan V (ESTD V)).Tame2 ∧
      (hypermapOfFan V (ESTD V)).Tame3 ∧ (hypermapOfFan V (ESTD V)).Tame4 ∧
      (hypermapOfFan V (ESTD V)).Tame5a :=
  ⟨⟨JGTDEBU2 h, JGTDEBU1 h⟩, ⟨JGTDEBU3 h, JGTDEBU4 h⟩, JGTDEBU5 h, JGTDEBU6 h, JGTDEBU7 h⟩

end Kepler.Sample
