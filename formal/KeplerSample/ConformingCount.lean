/-
Sample port, second part: towards Flyspeck's `GGRLKHP` (`fan/Conforming.hl`).

* `node_azim_sum`: the angles of a fully surrounded fan around a node add up to `2 π`
  (`SUM_AZIM_FAN_OF_NODE_EQ_2PI_I_FAN`, line 1687);
* `count_of_sums`: the double count of `SUM_CARD_FACE_NODE_DART_FAN` (line 1719), for any
  hypermap: if the faces have "solid angles" `2 π + Σ (angle - π)` that add up to `4 π`, and the
  angles around each node add up to `2 π`, then `2 F + 2 N = D + 4`;
* `planar_of_conforming_of'`: a conforming fan has a planar hypermap, given that the hypermap
  is connected (`WGVWSKE`) and that the solid angles of the faces add up to `4 π`
  (`SUM_SOL_IN_FACE_SET_EQ_4PI`, line 1456).

The proofs are direct.  For the angle sum: with the angle `c` from a fixed edge, the angle from
an edge `w` to the next edge is `c (next w) - c w`, plus `2 π` where `c` decreases; `c`
decreases at one edge only, the one where it is greatest.
-/
import KeplerSample.Conforming

namespace Kepler.Sample
open Set Function Real

/-! ### Orbits of a permutation of a finite set -/

section
variable {α : Type*} {D : Set α} {p : α → α}

theorem exists_period (hD : D.Finite) (hp : Permutes p D) {x : α} (hx : x ∈ D) :
    ∃ m, 0 < m ∧ p^[m] x = x := by
  obtain ⟨i, -, j, -, hij, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun n : ℕ => p^[n] x) (fun n _ => iterate_orbit hp n hx) hD
  have he' : p^[i] x = p^[j] x := he
  wlog h : i < j generalizing i j
  · exact this j i hij.symm he.symm he'.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)
  refine ⟨j - i, Nat.sub_pos_of_lt h, ?_⟩
  have : p^[i] (p^[j - i] x) = p^[i] x := by
    rw [← iterate_add_apply, Nat.add_sub_cancel' h.le]; exact he'.symm
  exact hp.2.1.iterate i this

theorem orbitMap_eq_of_mem (hD : D.Finite) (hp : Permutes p D) {x y : α} (hx : x ∈ D)
    (hy : y ∈ orbitMap p x) : orbitMap p y = orbitMap p x := by
  obtain ⟨n, -, rfl⟩ := hy
  obtain ⟨m, hm, hper⟩ := exists_period hD hp hx
  apply Subset.antisymm
  · rintro z ⟨k, -, rfl⟩
    exact ⟨k + n, Nat.zero_le _, (iterate_add_apply p k n x).symm⟩
  · rintro z ⟨k, -, rfl⟩
    refine ⟨k + (m * n - n), Nat.zero_le _, ?_⟩
    have hmn : n ≤ m * n := Nat.le_mul_of_pos_left n hm
    have h1 : p^[m * n] x = x := by rw [iterate_mul]; exact iterate_fixed hper n
    rw [← iterate_add_apply, add_assoc, Nat.sub_add_cancel hmn, iterate_add_apply, h1]

theorem orbit_bijOn (hD : D.Finite) (hp : Permutes p D) {x : α} (hx : x ∈ D) :
    BijOn p (orbitMap p x) (orbitMap p x) := by
  refine ⟨?_, hp.2.1.injOn, ?_⟩
  · rintro y ⟨n, -, rfl⟩
    exact ⟨n + 1, Nat.zero_le _, (iterate_succ_apply' p n x).symm⟩
  · rintro y ⟨n, -, rfl⟩
    obtain ⟨m, hm, hper⟩ := exists_period hD hp hx
    cases n with
    | zero =>
      refine ⟨p^[m - 1] x, ⟨m - 1, Nat.zero_le _, rfl⟩, ?_⟩
      have : p (p^[m - 1] x) = p^[m - 1 + 1] x := (iterate_succ_apply' p (m - 1) x).symm
      rw [this, Nat.sub_add_cancel hm]; exact hper
    | succ n => exact ⟨p^[n] x, ⟨n, Nat.zero_le _, rfl⟩, (iterate_succ_apply' p n x).symm⟩

theorem finite_setOfOrbits (hD : D.Finite) (p : α → α) : (setOfOrbits D p).Finite :=
  (hD.image (orbitMap p)).subset (by rintro o ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)

/-- A sum over the darts is the sum over the orbits of the sums over each orbit. -/
theorem finsum_orbits (hD : D.Finite) (hp : Permutes p D) (g : α → ℝ) :
    ∑ᶠ d ∈ D, g d = ∑ᶠ O ∈ setOfOrbits D p, ∑ᶠ d ∈ O, g d := by
  have hU : D = ⋃₀ setOfOrbits D p := by
    ext d
    constructor
    · intro hd; exact ⟨orbitMap p d, ⟨d, hd, rfl⟩, ⟨0, le_rfl, rfl⟩⟩
    · rintro ⟨O, ⟨x, hx, rfl⟩, hd⟩; exact orbit_subset hp hx hd
  conv_lhs => rw [hU]
  apply finsum_mem_sUnion
  · rintro O ⟨x, hx, rfl⟩ O' ⟨x', hx', rfl⟩ hne
    show Disjoint (orbitMap p x) (orbitMap p x')
    refine Set.disjoint_left.2 fun z hz hz' => hne ?_
    rw [← orbitMap_eq_of_mem hD hp hx hz, orbitMap_eq_of_mem hD hp hx' hz']
  · exact finite_setOfOrbits hD p
  · rintro O ⟨x, hx, rfl⟩; exact hD.subset (orbit_subset hp hx)

theorem finsum_const_mem {β : Type*} {T : Set β} (hT : T.Finite) (c : ℝ) :
    ∑ᶠ _x ∈ T, c = T.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hT, Finset.sum_const, nsmul_eq_mul,
    ncard_eq_toFinset_card T hT]

/-- The double count of `SUM_CARD_FACE_NODE_DART_FAN`. -/
theorem count_of_sums (H : Hypermap α) (g : α → ℝ) (S : Set α → ℝ)
    (hS : ∀ f ∈ H.faceSet, S f = 2 * π + ∑ᶠ d ∈ f, (g d - π))
    (h4 : ∑ᶠ f ∈ H.faceSet, S f = 4 * π) (hn : ∀ O ∈ H.nodeSet, ∑ᶠ d ∈ O, g d = 2 * π) :
    2 * H.numberOfFaces + 2 * H.numberOfNodes = H.dart.ncard + 4 := by
  have hD := H.finite_dart
  have hFfin : H.faceSet.Finite := finite_setOfOrbits hD _
  have hNfin : H.nodeSet.Finite := finite_setOfOrbits hD _
  have hS' : ∀ f ∈ H.faceSet, S f = 2 * π + ∑ᶠ d ∈ f, (g d + -π) := fun f hf => by
    rw [hS f hf]; simp only [sub_eq_add_neg]
  have e1 : ∑ᶠ f ∈ H.faceSet, S f =
      H.numberOfFaces * (2 * π) + ∑ᶠ f ∈ H.faceSet, ∑ᶠ d ∈ f, (g d + -π) := by
    rw [finsum_mem_congr rfl hS', finsum_mem_add_distrib hFfin, finsum_const_mem hFfin]; rfl
  have e2 : ∑ᶠ f ∈ H.faceSet, ∑ᶠ d ∈ f, (g d + -π) = ∑ᶠ d ∈ H.dart, (g d + -π) :=
    (finsum_orbits hD H.face_permutes _).symm
  have e3 : ∑ᶠ d ∈ H.dart, (g d + -π) = H.numberOfNodes * (2 * π) + H.dart.ncard * (-π) := by
    rw [finsum_mem_add_distrib hD, finsum_const_mem hD, finsum_orbits hD H.node_permutes g]
    have : ∑ᶠ O ∈ setOfOrbits H.dart H.nodeMap, ∑ᶠ d ∈ O, g d =
        ∑ᶠ _O ∈ setOfOrbits H.dart H.nodeMap, 2 * π := finsum_mem_congr rfl hn
    rw [this, finsum_const_mem (T := setOfOrbits H.dart H.nodeMap) hNfin]; rfl
  rw [e1, e2, e3] at h4
  have h : π * ((2 * H.numberOfFaces + 2 * H.numberOfNodes : ℕ) : ℝ) =
      π * ((H.dart.ncard + 4 : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast mul_left_cancel₀ pi_ne_zero h

end

/-! ### The angles around a node -/

section
variable {V : Set Space} {E : Set (Set Space)}

/-- A dart of a fully surrounded fan is an edge with a next edge at its node. -/
theorem dart_facts (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {a w : Space}
    (hd : (a, w) ∈ dartsOfHyp E V) :
    w ∈ EE a E ∧ ¬ EE a E ⊆ {w} ∧
      azimDart V E (a, w) = azim 0 a w (azimCycle (EE a E) 0 a w) ∧
      nnOfHyp 0 V E (a, w) = (a, azimCycle (EE a E) 0 a w) := by
  have hlt := hfs (a, w) (by rw [dartOfFan_eq hfan]; exact hd)
  have hne : a ≠ w := by
    rintro rfl
    unfold azimDart at hlt
    simp only [↓reduceIte] at hlt
    linarith [pi_pos]
  have ho : w ∈ EE a E := by
    rcases hd with ho | ⟨h1, -, -⟩
    · exact ho
    · exact absurd h1 hne
  unfold azimDart azimFan at hlt ⊢
  simp only [hne, ↓reduceIte, setOfEdge_eq hfan] at hlt ⊢
  by_cases hc : 1 < (EE a E).ncard
  · simp only [hc, ↓reduceIte] at hlt ⊢
    refine ⟨ho, fun hsub => ?_, by rw [sigmaFan_eq hfan ho], ?_⟩
    · have := ncard_le_ncard hsub (finite_singleton w)
      rw [ncard_singleton] at this
      omega
    · unfold nnOfHyp; simp only [hd, ↓reduceIte]
  · simp only [hc, ↓reduceIte] at hlt
    linarith [pi_pos]

/-- `SUM_AZIM_FAN_OF_NODE_EQ_2PI_I_FAN`: the angles around a node add up to `2 π`. -/
theorem node_azim_sum (hfan : FAN 0 V E) (hfs : fullySurrounded V E)
    {O : Set (Space × Space)} (hO : O ∈ (hypermapOfFan V E).nodeSet) :
    ∑ᶠ d ∈ O, azimDart V E d = 2 * π := by
  classical
  rw [hypermapOfFan_eq hfan] at hO
  obtain ⟨hdart, -, hnode, -⟩ := ELMS_OF_HYPERMAP_HYP hfan
  unfold Hypermap.nodeSet at hO
  rw [hdart, hnode] at hO
  obtain ⟨⟨v, u0⟩, hd0, rfl⟩ := hO
  obtain ⟨hDfin, -, hperm, -, -⟩ := HYP_is_hypermap hfan
  set nn := nnOfHyp 0 V E with hnn
  set O := orbitMap nn (v, u0) with hOdef
  have hOD : O ⊆ dartsOfHyp E V := orbit_subset hperm hd0
  have hOfin : O.Finite := hDfin.subset hOD
  have hb : BijOn nn O O := orbit_bijOn hDfin hperm hd0
  have hd0O : (v, u0) ∈ O := ⟨0, le_rfl, rfl⟩
  -- the darts of the orbit are at the node `v`
  have hfst : ∀ d ∈ O, d.1 = v := by
    rintro d ⟨n, -, rfl⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      have hdn : nn^[n] (v, u0) ∈ dartsOfHyp E V := iterate_orbit hperm n hd0
      have := (dart_facts hfan hfs (a := (nn^[n] (v, u0)).1) (w := (nn^[n] (v, u0)).2) hdn).2.2.2
      rw [hnn, this]; exact ih
  obtain ⟨hWfin, hcol, hinj⟩ := fan_cyclicAt hfan v
  have hu0 : u0 ∈ EE v E := (dart_facts hfan hfs hd0).1
  have cu0 := hcol u0 hu0
  set c : Space × Space → ℝ := fun d => azim 0 v u0 d.2 with hc
  -- the angle at a dart
  have key : ∀ d ∈ O, azimDart V E d = c (nn d) - c d + (if c (nn d) < c d then 2 * π else 0) ∧
      0 < azimDart V E d ∧ d.2 ∈ EE v E ∧
      (c (nn d) < c d → ∀ r ∈ EE v E, azim 0 v u0 r ≤ c d) := by
    rintro ⟨a, w⟩ hd
    have ha : a = v := hfst _ hd
    subst ha
    obtain ⟨hw, hns, hazim, hnnd⟩ := dart_facts hfan hfs (hOD hd)
    obtain ⟨s1, s2, s3⟩ := azimCycle_spec (fan_cyclicAt hfan a) hw hns
    set sw := azimCycle (EE a E) 0 a w
    have cw := hcol w hw
    have cs := hcol sw s2
    have hpos : 0 < azim 0 a w sw := by
      refine lt_of_le_of_ne (azim_nonneg _ _ _ _) fun h => s1 ?_
      exact (hinj w hw sw s2 h.symm).symm
    have hlt := azim_lt 0 a w sw
    have hadd := azim_add cu0 cw cs
    have n1 := azim_nonneg 0 a u0 sw
    have e1 : c (nn (a, w)) = azim 0 a u0 sw := by rw [hnn, hnnd]
    have e2 : c (a, w) = azim 0 a u0 w := rfl
    rw [hazim, e1, e2]
    refine ⟨?_, hpos, hw, ?_⟩
    · rcases hadd with h | h
      · rw [if_neg (by linarith)]; linarith
      · rw [if_pos (by linarith)]; linarith
    · intro hwrap r hr
      by_contra hcon
      push Not at hcon
      have cr := hcol r hr
      have hrw : r ≠ w := by rintro rfl; exact lt_irrefl _ hcon
      have hmin := s3 r hr hrw
      have h2 := azim_lt 0 a w r
      have h3 := azim_lt 0 a u0 r
      rcases azim_add cu0 cw cr with h' | h' <;> rcases hadd with h | h <;> linarith
  -- sums over the orbit
  rw [finsum_mem_eq_finite_toFinset_sum _ hOfin]
  set F := hOfin.toFinset with hF
  have hmemF : ∀ d, d ∈ F ↔ d ∈ O := fun d => hOfin.mem_toFinset
  have hcoe : (↑F : Set (Space × Space)) = O := hOfin.coe_toFinset
  have hsum : ∑ d ∈ F, azimDart V E d =
      ∑ d ∈ F, (c (nn d) - c d + (if c (nn d) < c d then 2 * π else 0)) :=
    Finset.sum_congr rfl fun d hd => (key d ((hmemF d).1 hd)).1
  have hperm' : ∑ d ∈ F, c (nn d) = ∑ d ∈ F, c d := by
    refine Finset.sum_nbij nn (fun d hd => (hmemF _).2 (hb.mapsTo ((hmemF d).1 hd))) ?_ ?_
      (fun _ _ => rfl)
    · rw [hcoe]; exact hb.injOn
    · rw [hcoe]; exact hb.surjOn
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hperm', sub_self, zero_add,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul] at hsum
  have hle : (F.filter fun d => c (nn d) < c d).card ≤ 1 := by
    refine Finset.card_le_one.2 fun d hd d' hd' => ?_
    obtain ⟨hdO, hwrap⟩ := Finset.mem_filter.1 hd
    obtain ⟨hdO', hwrap'⟩ := Finset.mem_filter.1 hd'
    rw [hmemF] at hdO hdO'
    obtain ⟨-, -, hw, hmax⟩ := key d hdO
    obtain ⟨-, -, hw', hmax'⟩ := key d' hdO'
    have h1 : azim 0 v u0 d.2 = azim 0 v u0 d'.2 :=
      le_antisymm (hmax' hwrap' _ hw) (hmax hwrap _ hw')
    have h2 := hinj _ hw _ hw' (azim_eq_zero_of_eq cu0 (hcol _ hw) (hcol _ hw') h1)
    exact Prod.ext ((hfst d hdO).trans (hfst d' hdO').symm) h2
  have hpos : 0 < ∑ d ∈ F, azimDart V E d :=
    Finset.sum_pos (fun d hd => (key d ((hmemF d).1 hd)).2.1) ⟨(v, u0), (hmemF _).2 hd0O⟩
  rw [hsum] at hpos ⊢
  obtain hk | hk : (F.filter fun d => c (nn d) < c d).card = 0 ∨
      (F.filter fun d => c (nn d) < c d).card = 1 := by omega
  · rw [hk] at hpos; simp at hpos
  · rw [hk]; simp

/-- A conforming fan has a planar hypermap, given that the hypermap is connected (`WGVWSKE`)
and that the solid angles of the faces add up to `4 π` (`SUM_SOL_IN_FACE_SET_EQ_4PI`). -/
theorem planar_of_conforming_of' (hfan : FAN 0 V E) (hconf : conforming V E)
    (hconn : (hypermapOfFan V E).numberOfComponents = 1)
    (h4 : ∑ᶠ f ∈ (hypermapOfFan V E).faceSet, sol 0 (dartsetLeadsInto 0 V E f) = 4 * π) :
    (hypermapOfFan V E).Planar :=
  planar_of_conforming_of hfan hconf hconn
    (count_of_sums _ (azimDart V E) (fun f => sol 0 (dartsetLeadsInto 0 V E f))
      (fun f hf => (hconf.2.2.2.1 f hf).2.2) h4 fun _ hO => node_azim_sum hfan hconf.1 hO)

end

end Kepler.Sample
