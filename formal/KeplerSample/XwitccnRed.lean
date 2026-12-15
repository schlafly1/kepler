/-
Sample port: the reduction of `XWITCCN` (`local/XWITCCN.hl`) to two facts of geometry.

The configurations are sequences `ℕ → Space`, with the topology of pointwise convergence.

* `Scs.BBs0 s`: the conditions of `BBs s` other than the fan (annulus, period, distances);
  `isCompact_BBs0`: it is compact.
* `isClosed_BBs`: `BBs s` is closed if every limit of configurations is a convex local fan
  (`FanLimit s`).
* `BBprime_ne_empty`: if `BBs s` is closed and `taustar s` is continuous on it, a configuration
  with `taustar < 0` gives a minimizer.
* `XWITCCN_of_fan`: `XWITCCN_concl`, if `FanLimit s` and the continuity of `taustar s` hold for
  the seven initial systems with `3 < k`.  The triangle is `XWITCCN_3`.

Not Flyspeck's proof, which has a block for each system.  `FanLimit` and the continuity are
stated and not proved here.
-/
import KeplerSample.Xwitccn3

namespace Kepler.Sample
open Set Function Metric

theorem isClosed_ballAnnulus : IsClosed ballAnnulus := by
  unfold ballAnnulus
  exact isClosed_closedBall.sdiff isOpen_ball

namespace Scs

/-- The conditions of `BBs s` other than the fan. -/
def BBs0 (s : Scs) : Set (ℕ → Space) :=
  {vv | (∀ i, vv i ∈ ballAnnulus) ∧ periodic vv s.k ∧
    ∀ i j, s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j}

theorem BBs_subset (s : Scs) : s.BBs ⊆ s.BBs0 :=
  fun vv h => ⟨fun i => h.1 ⟨i, rfl⟩, h.2.1, h.2.2.1⟩

theorem isClosed_BBs0 (s : Scs) : IsClosed s.BBs0 := by
  have h1 : IsClosed {vv : ℕ → Space | ∀ i, vv i ∈ ballAnnulus} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_ballAnnulus.preimage (continuous_apply i)
  have h2 : IsClosed {vv : ℕ → Space | periodic vv s.k} := by
    unfold periodic
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) (continuous_apply _)
  have h3 : IsClosed {vv : ℕ → Space |
      ∀ i j, s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j} := by
    simp only [setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    have hd : Continuous fun vv : ℕ → Space => dist (vv i) (vv j) :=
      (continuous_apply i).dist (continuous_apply j)
    exact (isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const)
  exact h1.inter (h2.inter h3)

theorem isCompact_BBs0 (s : Scs) : IsCompact s.BBs0 := by
  have hK : IsCompact (Set.pi univ fun _ : ℕ => closedBall (0 : Space) (2 * 1.26)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact hK.of_isClosed_subset s.isClosed_BBs0 fun vv h i _ => (h.1 i).1

/-- Every limit of configurations is a convex local fan. -/
def FanLimit (s : Scs) : Prop :=
  ∀ vv ∈ closure s.BBs, convexLocalFan (nodes vv) (edges vv) (darts vv)

theorem isClosed_BBs {s : Scs} (h : s.FanLimit) : IsClosed s.BBs := by
  refine closure_subset_iff_isClosed.1 fun vv hvv => ?_
  have h0 : vv ∈ s.BBs0 := closure_minimal s.BBs_subset s.isClosed_BBs0 hvv
  exact ⟨by rintro _ ⟨i, rfl⟩; exact h0.1 i, h0.2.1, h0.2.2, Or.inr (h vv hvv)⟩

/-- A continuous `taustar` on a closed set of configurations has a minimizer. -/
theorem BBprime_ne_empty {s : Scs} (hcl : IsClosed s.BBs) (hc : ContinuousOn s.taustar s.BBs)
    {vv : ℕ → Space} (hvv : vv ∈ s.BBs) (hneg : s.taustar vv < 0) : s.BBprime ≠ ∅ := by
  have hK : IsCompact s.BBs := s.isCompact_BBs0.of_isClosed_subset hcl s.BBs_subset
  obtain ⟨ww, hww, hmin⟩ := hK.exists_isMinOn ⟨vv, hvv⟩ hc
  have h := isMinOn_iff.1 hmin
  exact nonempty_iff_ne_empty.1 ⟨ww, hww, h, lt_of_le_of_lt (h vv hvv) hneg⟩

end Scs

/-- `XWITCCN`, from the two facts of geometry for the systems with a fan. -/
theorem XWITCCN_of_fan
    (H : ∀ s ∈ sInitList, 3 < s.k → s.FanLimit ∧ ContinuousOn s.taustar s.BBs) :
    XWITCCN_concl := by
  intro s hs vv hvv hneg
  by_cases hk : 3 < s.k
  · obtain ⟨h1, h2⟩ := H s hs hk
    exact Scs.BBprime_ne_empty (Scs.isClosed_BBs h1) h2 hvv hneg
  · have e : s = scs_3I1 := by
      simp only [sInitList, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | rfl
        | exact absurd (by show (3 : ℕ) < _; norm_num [mkUnadorned, scs_6I1, scs_5I1, scs_4I1,
            scs_5I2, scs_4I2, scs_5I3, scs_4I3]) hk
    subst e
    exact XWITCCN_3 hvv hneg

end Kepler.Sample
