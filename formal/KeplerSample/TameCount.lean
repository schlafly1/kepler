/-
Sample port of Flyspeck's `tame/JGTDEBU.hl`, `JGTDEBU8`, `JGTDEBU10`, `JGTDEBU11`: the
conditions `tame_8`, `tame_10`, `tame_11a` of a tame hypermap (`tame/tame_defs.hl`), for the
hypermap of the standard fan of a contravening packing.

For a fully surrounded fan:

* `node_eq`: the node of a dart at `v` is the set of the darts at `v`;
* `node_card_ge` (`SURROUNDED_IMP_CARD_NODE_GE_3`): a node has at least three darts, because its
  angles are less than `π` and add up to `2 π`;
* `number_of_nodes_fan`: there are as many nodes as points of `V`;
* `number_of_faces_ge`: there are at least three faces, because the darts of a node are in
  different faces.
-/
import KeplerSample.TameComb

namespace Kepler.Sample
open Set Function Real

/-! ### Definitions (`tame/tame_defs.hl`) -/

namespace Hypermap
variable {α : Type*} (H : Hypermap α)

/-- `tame_8 H`. -/
def Tame8 : Prop := H.numberOfFaces ≥ 3

/-- `tame_10 H`. -/
def Tame10 : Prop := H.numberOfNodes ∈ ({13, 14, 15} : Set ℕ)

/-- `tame_11a H`. -/
def Tame11a : Prop := ∀ x ∈ H.dart, (H.node x).ncard ≥ 3

end Hypermap

variable {V : Set Space} {E : Set (Set Space)}

/-! ### Nodes -/

theorem nn_iterate (hfan : FAN 0 V E) {v a : Space} (ha : a ∈ EE v E) (n : ℕ) :
    (nnOfHyp 0 V E)^[n] (v, a) = (v, (azimCycle (EE v E) 0 v)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    have hmem : (azimCycle (EE v E) 0 v)^[n] a ∈ EE v E :=
      (azimCycle_bijOn (fan_cyclicAt hfan v)).mapsTo.iterate n ha
    have hd : (v, (azimCycle (EE v E) 0 v)^[n] a) ∈ dartsOfHyp E V := Or.inl hmem
    simp only [nnOfHyp, hd, ↓reduceIte]

/-- The node of a dart at `v` is the set of the darts at `v`. -/
theorem node_eq (hfan : FAN 0 V E) {v a : Space} (ha : a ∈ EE v E) :
    orbitMap (nnOfHyp 0 V E) (v, a) = {d | d ∈ dartsOfHyp E V ∧ d.1 = v} := by
  apply Subset.antisymm
  · rintro _ ⟨n, -, rfl⟩
    rw [nn_iterate hfan ha]
    exact ⟨Or.inl ((azimCycle_bijOn (fan_cyclicAt hfan v)).mapsTo.iterate n ha), rfl⟩
  · rintro ⟨w, b⟩ ⟨hd, hw⟩
    have hw' : w = v := hw
    subst hw'
    rcases hd with hb | ⟨-, -, he⟩
    · obtain ⟨n, hn⟩ := azimCycle_orbit (fan_cyclicAt hfan w) ha hb
      exact ⟨n, Nat.zero_le _, by rw [nn_iterate hfan ha, hn]⟩
    · have he' : EE w E = ∅ := he
      rw [he'] at ha
      exact absurd ha (notMem_empty _)

/-- A node of a fully surrounded fan has an edge. -/
theorem exists_edge_at (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v : Space}
    (hv : v ∈ V) : ∃ a, a ∈ EE v E := by
  by_contra h
  have he : EE v E = ∅ := eq_empty_of_forall_notMem fun a ha => h ⟨a, ha⟩
  have hd : (v, v) ∈ dartsOfHyp E V := Or.inr ⟨rfl, hv, he⟩
  exact (dart_edge hfan hfs hd).2.2.2.2.2 rfl

/-- `SURROUNDED_IMP_CARD_NODE_GE_3`. -/
theorem node_card_ge (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {x : Space × Space}
    (hx : x ∈ dartsOfHyp E V) : 3 ≤ (orbitMap (nnOfHyp 0 V E) x).ncard := by
  obtain ⟨hd, -, hn, -⟩ := fan_elms hfan
  obtain ⟨hDfin, -, hperm, -, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hO : orbitMap (nnOfHyp 0 V E) x ∈ (hypermapOfFan V E).nodeSet := by
    unfold Hypermap.nodeSet
    rw [hd, hn]
    exact ⟨x, hx, rfl⟩
  have hsum := node_azim_sum hfan hfs hO
  have hsub : orbitMap (nnOfHyp 0 V E) x ⊆ dartsOfHyp E V := by
    rintro _ ⟨n, -, rfl⟩
    exact iterate_orbit hperm n hx
  have hfin := hDfin.subset hsub
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
  have hne : hfin.toFinset.Nonempty := ⟨x, hfin.mem_toFinset.2 ⟨0, le_rfl, rfl⟩⟩
  have hlt : ∑ d ∈ hfin.toFinset, azimDart V E d < ∑ _d ∈ hfin.toFinset, π :=
    Finset.sum_lt_sum_of_nonempty hne fun d hd' =>
      hfs d (by rw [dartOfFan_eq hfan]; exact hsub (hfin.mem_toFinset.1 hd'))
  rw [Finset.sum_const, nsmul_eq_mul, hsum, ← ncard_eq_toFinset_card _ hfin] at hlt
  by_contra hc
  push Not at hc
  have h2 : ((orbitMap (nnOfHyp 0 V E) x).ncard : ℝ) ≤ 2 := by
    exact_mod_cast Nat.lt_succ_iff.1 hc
  nlinarith [pi_pos]

/-- A fully surrounded fan has as many nodes as points. -/
theorem number_of_nodes_fan (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    (hypermapOfFan V E).numberOfNodes = V.ncard := by
  obtain ⟨hd, -, hn, -⟩ := fan_elms hfan
  unfold Hypermap.numberOfNodes Hypermap.nodeSet
  rw [hd, hn]
  have himg : setOfOrbits (dartsOfHyp E V) (nnOfHyp 0 V E) =
      (fun v => {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v}) '' V := by
    ext O
    constructor
    · rintro ⟨⟨v, a⟩, hx, rfl⟩
      obtain ⟨ho, hv, -⟩ := dart_edge hfan hfs hx
      exact ⟨v, hv, (node_eq hfan ho).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨a, ha⟩ := exists_edge_at hfan hfs hv
      exact ⟨(v, a), Or.inl ha, (node_eq hfan ha).symm⟩
  rw [himg]
  refine InjOn.ncard_image ?_
  intro v hv w _ h
  obtain ⟨a, ha⟩ := exists_edge_at hfan hfs hv
  have h' : {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v} =
      {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = w} := h
  have hm : (v, a) ∈ {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v} := ⟨Or.inl ha, rfl⟩
  rw [h'] at hm
  exact hm.2

/-- A fully surrounded fan has at least three faces. -/
theorem number_of_faces_ge (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    3 ≤ (hypermapOfFan V E).numberOfFaces := by
  obtain ⟨hd, -, hn, hf⟩ := fan_elms hfan
  obtain ⟨hDfin, -, hpn, -, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hs := HYPERMAP_OF_FAN_SIMPLE hfan hfs
  unfold Hypermap.Simple Hypermap.node Hypermap.face at hs
  rw [hd, hn, hf] at hs
  unfold Hypermap.numberOfFaces Hypermap.faceSet
  rw [hd, hf]
  obtain ⟨v, hv⟩ : V.Nonempty := by
    by_contra h
    exact hfan.2.2.1.2 (not_nonempty_iff_eq_empty.1 h).subset
  obtain ⟨a, ha⟩ := exists_edge_at hfan hfs hv
  have hx : (v, a) ∈ dartsOfHyp E V := Or.inl ha
  have h3 := node_card_ge hfan hfs hx
  have hsubN : orbitMap (nnOfHyp 0 V E) (v, a) ⊆ dartsOfHyp E V := by
    rintro _ ⟨n, -, rfl⟩
    exact iterate_orbit hpn n hx
  have hinj : InjOn (orbitMap (ffOfHyp 0 V E)) (orbitMap (nnOfHyp 0 V E) (v, a)) := by
    intro y hy y' hy' h
    have h1 : y' ∈ orbitMap (ffOfHyp 0 V E) y := by
      rw [h]; exact ⟨0, le_rfl, rfl⟩
    have h2 : y' ∈ orbitMap (nnOfHyp 0 V E) y := by
      rw [orbitMap_eq_of_mem hDfin hpn hx hy]; exact hy'
    have h4 : y' ∈ ({y} : Set (Space × Space)) := by
      rw [← hs y (hsubN hy)]; exact ⟨h2, h1⟩
    exact (mem_singleton_iff.1 h4).symm
  rw [← hinj.ncard_image] at h3
  refine h3.trans (ncard_le_ncard ?_ (finite_setOfOrbits hDfin _))
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hsubN hy, rfl⟩

/-! ### Contravening packings (`tame/JGTDEBU.hl`) -/

/-- `JGTDEBU8`. -/
theorem JGTDEBU8 (h : contravening V) : (hypermapOfFan V (ESTD V)).Tame8 :=
  number_of_faces_ge (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h)

/-- `JGTDEBU10`. -/
theorem JGTDEBU10 (h : contravening V) : (hypermapOfFan V (ESTD V)).Tame10 := by
  unfold Hypermap.Tame10
  rw [number_of_nodes_fan (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h)]
  simpa using h.2.2.2.2.1

/-- `JGTDEBU11`. -/
theorem JGTDEBU11 (h : contravening V) : (hypermapOfFan V (ESTD V)).Tame11a := by
  obtain ⟨hd, -, hn, -⟩ := fan_elms (CONTRAVENING_FAN h)
  unfold Hypermap.Tame11a Hypermap.node
  rw [hd, hn]
  exact fun x hx =>
    node_card_ge (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h) hx

end Kepler.Sample
