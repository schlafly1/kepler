/-
Sample port: `tame_planar_hypermap_restricted` (`general/the_main_statement.hl`), the step of the
main statement after `MQMSMAB`.

* `Hypermap.IsRestricted`: `is_restricted` (`hypermap/hypermap.hl`);
* `tame_planar_hypermap_restricted`: a tame planar hypermap is restricted;
* `contravening_restricted`: the hypermap of a contravening packing is restricted, from
  `kcblrqc_ineq_def` and `lp_main_estimate`.
-/
import KeplerSample.Bdjyffb

namespace Kepler.Sample
open Set Function

namespace Hypermap
variable {α : Type*} (H : Hypermap α)

/-- `is_restricted H`. -/
def IsRestricted : Prop :=
  H.dart ≠ ∅ ∧ H.Planar ∧ H.Plain ∧ H.Connected ∧ H.Simple ∧ H.IsNoDoubleJoins ∧
    H.IsEdgeNondegenerate ∧ H.IsNodeNondegenerate ∧ ∀ x ∈ H.dart, 3 ≤ (H.face x).ncard

/-- `tame_planar_hypermap_restricted`. -/
theorem tame_planar_hypermap_restricted (h : H.TamePlanarHypermap) : H.IsRestricted := by
  obtain ⟨⟨hplain, hplanar⟩, ⟨hconn, hsimple⟩, h3, -, h5, h8, h9, -, h11, -, -, -⟩ := h
  refine ⟨?_, hplanar, hplain, hconn, hsimple, h5, h3, ?_, fun x hx => (h9 x hx).1⟩
  · intro he
    have h0 : H.faceSet = ∅ := by
      ext o
      simp only [faceSet, setOfOrbits, he, mem_empty_iff_false, false_and, exists_false,
        mem_setOf_eq]
    have h8' : H.numberOfFaces ≥ 3 := h8
    unfold numberOfFaces at h8'
    rw [h0, ncard_empty] at h8'
    omega
  · intro x hx hfix
    have hone : H.node x = {x} := (orbit_one_point _ x).1 hfix
    have := h11 x hx
    rw [hone, ncard_singleton] at this
    omega

end Hypermap

/-- The hypermap of a contravening packing is restricted. -/
theorem contravening_restricted (ineqs : Flyspeck.P_kcblrqc_ineq_def) (hmain : lpMainEstimate)
    {V : Set Space} (h : contravening V) : (hypermapOfFan V (ESTD V)).IsRestricted :=
  Hypermap.tame_planar_hypermap_restricted _ (MQMSMAB ineqs hmain V h)

end Kepler.Sample
