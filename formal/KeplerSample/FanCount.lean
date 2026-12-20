/-
The number of darts of a fully surrounded fan: `fan_dart_count`,
`card darts + 12 ≤ 6 * card V`.

The hypermap of the fan is planar and connected (`GGRLKHP`, `connected_of_conforming`, with
`PIIJBJK`), it has twice as many darts as edges, at most as many nodes as the fan
(`nodes_le`), and every face has at least three darts (`three_le_face`).
-/
import KeplerSample.FaceSolid
import KeplerSample.Connected

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

/-- A face of a fully surrounded fan has at least three darts. -/
theorem three_le_face (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {f : Set (Space × Space)}
    (hf : f ∈ setOfOrbits (dartsOfHyp E V) (ffOfHyp 0 V E)) : 3 ≤ f.ncard := by
  obtain ⟨d0, hd0, rfl⟩ := hf
  obtain ⟨hDfin, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  obtain ⟨v, K, hC, -, -, hinj⟩ := exists_chain hfan hfs hd0
  have hK := chain_K hfan hC
  have hfin : (orbitMap (ffOfHyp 0 V E) d0).Finite := hDfin.subset (orbit_subset hperm hd0)
  have hsub : (fun j => (ffOfHyp 0 V E)^[j] d0) '' (Finset.range (K + 1) : Set ℕ) ⊆
      orbitMap (ffOfHyp 0 V E) d0 := by
    rintro _ ⟨j, -, rfl⟩
    exact ⟨j, Nat.zero_le j, rfl⟩
  have hcard : ((fun j => (ffOfHyp 0 V E)^[j] d0) '' (Finset.range (K + 1) : Set ℕ)).ncard =
      K + 1 := by
    have hio : InjOn (fun j => (ffOfHyp 0 V E)^[j] d0) (Finset.range (K + 1) : Set ℕ) := by
      intro i hi j hj h
      have hi' : i < K + 1 := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      have hj' : j < K + 1 := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      exact hinj i j (by omega) (by omega) h
    rw [hio.ncard_image, ncard_coe_finset, Finset.card_range]
  have := ncard_le_ncard hsub hfin
  omega

theorem three_faces_le (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    3 * (hypermapOfFan V E).numberOfFaces ≤ (dartsOfHyp E V).ncard := by
  obtain ⟨hDfin, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hF : (hypermapOfFan V E).numberOfFaces =
      (setOfOrbits (dartsOfHyp E V) (ffOfHyp 0 V E)).ncard := by
    unfold Hypermap.numberOfFaces; rw [faceSet_eq hfan]
  have hOfin := finite_setOfOrbits hDfin (ffOfHyp 0 V E)
  have h1 := finsum_orbits hDfin hperm (fun _ => (1 : ℝ))
  rw [finsum_const_mem hDfin, finsum_mem_eq_finite_toFinset_sum _ hOfin] at h1
  have h2 : ∑ O ∈ hOfin.toFinset, (3 : ℝ) ≤ ∑ O ∈ hOfin.toFinset, ∑ᶠ _d ∈ O, (1 : ℝ) := by
    refine Finset.sum_le_sum fun O hO => ?_
    have hO' := hOfin.mem_toFinset.1 hO
    have h3 := three_le_face hfan hfs hO'
    obtain ⟨x, hx, rfl⟩ := hO'
    rw [finsum_const_mem (hDfin.subset (orbit_subset hperm hx)), mul_one]
    exact_mod_cast h3
  rw [Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card _ hOfin, ← hF] at h2
  have h4 : ((3 * (hypermapOfFan V E).numberOfFaces : ℕ) : ℝ) ≤ ((dartsOfHyp E V).ncard : ℝ) := by
    push_cast; linarith
  exact_mod_cast h4

/-- The darts of a node. -/
theorem node_orbit_eq (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v u0 : Space}
    (hd0 : (v, u0) ∈ dartsOfHyp E V) :
    orbitMap (nnOfHyp 0 V E) (v, u0) = {d | d ∈ dartsOfHyp E V ∧ d.1 = v} := by
  obtain ⟨hDfin, -, hperm, -, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hW := fan_cyclicAt hfan v
  have hmaps := (azimCycle_bijOn hW).mapsTo
  have hu0 : u0 ∈ EE v E := (dart_facts hfan hfs hd0).1
  have hiter : ∀ n : ℕ, (nnOfHyp 0 V E)^[n] (v, u0) =
      (v, (azimCycle (EE v E) 0 v)^[n] u0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      have hmem : (v, (azimCycle (EE v E) 0 v)^[n] u0) ∈ dartsOfHyp E V :=
        Or.inl (hmaps.iterate n hu0)
      exact (dart_facts hfan hfs hmem).2.2.2
  ext d
  constructor
  · intro hd
    refine ⟨orbit_subset hperm hd0 hd, ?_⟩
    obtain ⟨n, -, rfl⟩ := hd
    rw [hiter n]
  · rintro ⟨hd, rfl⟩
    obtain ⟨a, u⟩ := d
    have hu : u ∈ EE a E := (dart_facts hfan hfs hd).1
    obtain ⟨n, hn⟩ := azimCycle_orbit hW hu0 hu
    exact ⟨n, Nat.zero_le n, by rw [hiter n, hn]⟩

theorem nodes_le (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    (hypermapOfFan V E).numberOfNodes ≤ V.ncard := by
  have hVfin : V.Finite := hfan.2.2.1.1
  have hN : (hypermapOfFan V E).nodeSet = setOfOrbits (dartsOfHyp E V) (nnOfHyp 0 V E) := by
    rw [hypermapOfFan_eq hfan]
    obtain ⟨hdart, -, hnode, -⟩ := ELMS_OF_HYPERMAP_HYP hfan (x := 0)
    unfold Hypermap.nodeSet
    rw [hdart, hnode]
  have hsub : setOfOrbits (dartsOfHyp E V) (nnOfHyp 0 V E) ⊆
      (fun v => {d : Space × Space | d ∈ dartsOfHyp E V ∧ d.1 = v}) '' V := by
    rintro O ⟨⟨v, u0⟩, hd0, rfl⟩
    have hu0 : u0 ∈ EE v E := (dart_facts hfan hfs hd0).1
    exact ⟨v, hfan.1 ⟨{v, u0}, hu0, by simp⟩, (node_orbit_eq hfan hfs hd0).symm⟩
  unfold Hypermap.numberOfNodes
  rw [hN]
  exact (ncard_le_ncard hsub (hVfin.image _)).trans (ncard_image_le hVfin)

/-- A fully surrounded fan with `n` nodes has at most `6 n - 12` darts. -/
theorem fan_dart_count (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    (dartsOfHyp E V).ncard + 12 ≤ 6 * V.ncard := by
  have hconf := PIIJBJK hfan hfs
  have hpl := GGRLKHP hfan hconf
  have hc := connected_of_conforming hfan hconf
  have hE := card_dart_eq_two_mul_edges hfan hfs
  have hF := three_faces_le hfan hfs
  have hN := nodes_le hfan hfs
  have hD : (hypermapOfFan V E).dart = dartsOfHyp E V := by
    rw [hypermapOfFan_eq hfan]; exact (ELMS_OF_HYPERMAP_HYP hfan).1
  unfold Hypermap.Planar at hpl
  rw [hD] at hpl hE
  omega

end Kepler.Sample
