/-
Sample port: the chain from a contravening packing to a contradiction, the second half of the
proof of `kepler_conjecture_with_assumptions` (`general/the_main_statement.hl`).

`no_contravening`: there is no contravening packing, given

* the records `kcblrqc_ineq_def` and `lp_ineqs` of the nonlinear inequalities;
* `lpMainEstimate` (`JEJTVGB`);
* `Tame.TameClassification`, which is proved (`Kepler.tame_classification`);
* `RestrictedHypermapsArePlanegraphs` (`restricted_hypermaps_are_planegraphs_v4`, proved in
  Flyspeck in `tame/reduction1.hl` to `tame/reduction5.hl`);
* `TameCorrespondenceIso` (`tame_correspondence_iso`, `tame/WMLNYMD.hl`);
* `GoodLinearProgrammingResults Tame.Archive` (`good_linear_programming_results`: the graphs of
  the archive are good lists, and the linear programs exclude each of them).

The last three are stated here and not proved here; the first of them is proved in
`PlaneGraphsProof.lean` (`restricted_hypermaps_are_planegraphs`).  The steps: `MQMSMAB`,
`tame_planar_hypermap_restricted`, `JCAJYDU`, the classification, `ELLLNYZ`, and, when the
isomorphism reverses the orientation, `iso_opposite`, `hypermap_of_fan_neg` and
`contravening_neg`.

`goodGraph` is `good_graph_v4` for the graphs of `KeplerTame`.  `Tame.Graph.facesAt g v` is the
empty list when `v` is not an index of `faceListAt g`, where HOL Light's `EL` is unspecified.
-/
import KeplerSample.Restricted
import KeplerSample.ListHyp
import KeplerSample.Elllnyz
import KeplerSample.Asfutbf
import KeplerTame.Classification

namespace Kepler.Sample
open Set Function

/-- `facesAt_v2`. -/
def facesAtV2 (g : Tame.Graph) (v : ℕ) : List Tame.Face :=
  g.faces.filter fun f => decide (v ∈ f.vertices)

/-- `good_faces_v3`. -/
def goodFaces (g : Tame.Graph) : Prop :=
  ∀ v ∈ g.vertices, (facesAtV2 g v).Perm (g.facesAt v)

/-- `good_graph_v4`. -/
def goodGraph (g : Tame.Graph) : Prop :=
  GoodList (Tame.fgraph g) ∧ GoodListNodes (Tame.fgraph g) ∧ g.final = true ∧
    (∀ l ∈ Tame.fgraph g, l.Nodup) ∧ goodFaces g ∧
    {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g)

/-- `restricted_hypermaps_are_planegraphs_v4`.  Proved in `PlaneGraphsProof.lean`
(`restricted_hypermaps_are_planegraphs`). -/
def RestrictedHypermapsArePlanegraphs : Prop :=
  ∀ Ln : List (List ℕ), GoodList Ln ∧ GoodListNodes Ln ∧ (hypermapOfList Ln).IsRestricted →
    ∃ g, (Tame.PlaneGraphs g ∧ goodGraph g) ∧
      (hypermapOfList Ln).Iso (hypermapOfList (Tame.fgraph g))

/-- The statement of `tame_correspondence_iso`, for hypermaps on pairs of points.  Not proved
here. -/
def TameCorrespondenceIso : Prop :=
  ∀ (g : Tame.Graph) (H : Hypermap (Space × Space)), goodGraph g → H.TamePlanarHypermap →
    H.Iso (hypermapOfList (Tame.fgraph g)) → Tame.tame g

/-- `good_linear_programming_results`.  Not proved here. -/
def GoodLinearProgrammingResults (a : List (List (List ℕ))) : Prop :=
  (∀ L ∈ a, GoodList L) ∧
    ∀ V : Set Space, Flyspeck.P_lp_ineqs → lpMainEstimate →
      (∃ L ∈ a, (hypermapOfFan V (ESTD V)).Iso (hypermapOfList L)) → ¬ contravening V

/-- There is no contravening packing: the second half of the proof of
`kepler_conjecture_with_assumptions`. -/
theorem no_contravening (ineqs : Flyspeck.P_kcblrqc_ineq_def) (lp : Flyspeck.P_lp_ineqs)
    (hmain : lpMainEstimate) (hclass : Tame.TameClassification)
    (hplane : RestrictedHypermapsArePlanegraphs) (hcorr : TameCorrespondenceIso)
    (hlp : GoodLinearProgrammingResults Tame.Archive) (V : Set Space) : ¬ contravening V := by
  intro hV
  have htame := MQMSMAB ineqs hmain V hV
  have hres := Hypermap.tame_planar_hypermap_restricted _ htame
  obtain ⟨g, ⟨hpg, hgood⟩, hiso⟩ :=
    JCAJYDU (fun g => Tame.PlaneGraphs g ∧ goodGraph g) Tame.fgraph hplane _ hres
  have hgt := hcorr g _ hgood htame hiso
  obtain ⟨y, hy, hyiso⟩ := hclass g hpg hgt
  rcases ELLLNYZ hgood.1 (hlp.1 y hy) hyiso with h | h
  · exact hlp.2 V lp hmain ⟨y, hy, hiso.trans h⟩ hV
  · exact hlp.2 (negS V) lp hmain
      ⟨y, hy, (hypermap_of_fan_neg hV).trans ((Hypermap.iso_opposite hiso).trans h)⟩
      (contravening_neg hV)

end Kepler.Sample
