/-
The skeleton of the proof of the Kepler conjecture.

Flyspeck's final theorem (`text_formalization/general/the_kepler_conjecture.hl`) is

    |- import_tame_classification /\ the_nonlinear_inequalities ==> the_kepler_conjecture

and the two hypotheses are established by computation: the classification of tame plane graphs
(Isabelle) and the nonlinear inequalities (HOL Light).  The linear programs are used inside the
proof of the implication.

This file states the same decomposition in Lean.  Every part is proved; the project does not use
`sorry`.  The two computations, and the linear programs, are checked by compiled code
(`native_decide`); `README.md` says what is trusted.

| Item | Status |
|---|---|
| `KeplerConjecture` | stated (`Kepler.Statement`) |
| `Tame.TameClassification` | proved (`tame_classification` below) |
| `Tame.tameEnumArchive` | proved (`KeplerTameCheck`, by `native_decide`) |
| `Tame.tameMaxGon` | proved (`KeplerTame.MaxGon`) |
| `Tame.tameEnumComplete` | proved (`TameProofs.Completeness`) |
| `NonlinearInequalities` | stated (`KeplerIneq`, generated from the HOL Light sources) |
| `nonlinear_inequalities` | proved, from the 813 statements of the folder `inequalities` (`nonlinear_inequalities_of_prepared`), which are proved with realfp in `KeplerIneq/PrepLib` |
| `kepler_of_tame_and_nonlinear` | proved (`Kepler.Sample.kepler_conjecture_of_nonlinear`, `KeplerSample/EdgeModelProof.lean`) |
-/
import Kepler.Statement
import KeplerTameCheck
import KeplerTame.MaxGon
import TameProofs.Completeness
import TameProofs.IsoEquiv
import KeplerIneq.Derive.All
import KeplerIneq.PrepLib.All
import KeplerSample.EdgeModelProof

namespace Kepler

/-! ### The tame graph classification -/

/-- Every tame plane graph is isomorphic to one of the 19,715 graphs of the archive. -/
theorem tame_classification : Tame.TameClassification :=
  Tame.tameClassification_of Tame.tameEnumComplete Tame.tameMaxGon Tame.tameEnumArchive

/-- The classification with isomorphism as HOL Light and Isabelle state it (sets of faces and
their quotient by rotation; `TameProofs/IsoEquiv.lean`).  Flyspeck:

    import_tame_classification <=>
      (!g. PlaneGraphs g /\ tame g ==> (?y. y IN archive /\ iso_fgraph (fgraph g) y)) -/
theorem tame_classification_hol (g : Tame.Graph) (hg : Tame.PlaneGraphs g) (ht : Tame.tame g) :
    ∃ y ∈ Tame.Archive, Tame.HOL.isoFgraph (Tame.fgraph g) y := by
  obtain ⟨a, ha, hiso⟩ := tame_classification g hg ht
  exact ⟨a, ha, (Tame.isoFgraph_iff _ _).2 hiso⟩

/-! ### The nonlinear inequalities

Flyspeck's `the_nonlinear_inequalities` is a conjunction of six parts, each a conjunction of
records of the list `!Ineq.ineqs`: inequalities about functions of the edge lengths of simplices
(dihedral angle, solid angle, volume and so on).  The library `KeplerIneq` has the Flyspeck
definitions of these functions and one Lean proposition for each of the 541 records, translated
term by term from the HOL Light sources (`KeplerIneq/Basic.lean` states the conventions).

The folder `inequalities` of this repository proves 812 Lean theorems, the records of Flyspeck's
`prep.hl`, from which Flyspeck derives the 541 records.  They are stated with transcribed, partly
simplified definitions, repeated in each file.  The derivation of the 541 records from them is in
Lean (`KeplerIneq/Derive`):

    Flyspeck.theNonlinearInequalities_of_prepared :
      PreparedNonlinear → PreparedConstants → TheNonlinearInequalities

where `PreparedNonlinear` is the conjunction of the 812 statements and `PreparedConstants` one more
statement proved with realfp.  The 813 proofs are the modules of `KeplerIneq/PrepLib`, made from
the files of the folder `inequalities` by `scripts/mk_prep_lib.py`: the same theorems and proofs,
stated with the shared definitions of `KeplerIneq/PrepDefs.lean`.  Each proof checks a certificate
(a subdivision of the domain into boxes) with realfp's `interval_grid`. -/

/-- Flyspeck's `the_nonlinear_inequalities`. -/
def NonlinearInequalities : Prop := Flyspeck.TheNonlinearInequalities

theorem nonlinear_inequalities_of_prepared (P : Flyspeck.PreparedNonlinear)
    (C : Flyspeck.PreparedConstants) : NonlinearInequalities :=
  Flyspeck.theNonlinearInequalities_of_prepared P C

theorem nonlinear_inequalities : NonlinearInequalities :=
  nonlinear_inequalities_of_prepared Flyspeck.preparedNonlinear Flyspeck.preparedConstants

/-! ### The reduction

This is the mathematical body of the Hales proof: from a counterexample one obtains a tame plane
graph, and the linear programs of each archive graph exclude it.  It is proved in the library
`KeplerSample`: the packing chapter (a counterexample gives a contravening packing) and the
exclusion of contravening packings. -/

/-- Flyspeck: `import_tame_classification /\ the_nonlinear_inequalities ==> the_kepler_conjecture`. -/
theorem kepler_of_tame_and_nonlinear :
    Tame.TameClassification → NonlinearInequalities → KeplerConjecture :=
  fun hclass h => Sample.kepler_conjecture_of_nonlinear h hclass

/-- The Kepler conjecture. -/
theorem kepler_conjecture : KeplerConjecture :=
  kepler_of_tame_and_nonlinear tame_classification nonlinear_inequalities

end Kepler
