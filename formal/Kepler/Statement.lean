/-
The statement of the Kepler conjecture.

This is Flyspeck's `the_kepler_conjecture` (`text_formalization/general/the_main_statement.hl`):

    !V. packing V ==> (?c. !r. &1 <= r ==>
        &(CARD(V INTER ball(vec 0,r))) <= pi * r pow 3 / sqrt(&18) + c * r pow 2)

A packing `V` is the set of centres of non-overlapping balls of radius 1.  The balls with centre
in the ball of radius `r` have total volume `|V ∩ B(0,r)| · 4π/3`, the ball of radius `r` has volume
`4πr³/3`, so the inequality says that the density is at most `π/√18` up to an error of order `1/r`.
-/
import Mathlib

namespace Kepler

/-- Euclidean three-dimensional space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- A packing: any two distinct points are at distance at least 2.
(Flyspeck: `packing V <=> !u v. V u /\ V v /\ dist(u,v) < &2 ==> u = v`.) -/
def Packing (V : Set Space) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u ≠ v → 2 ≤ dist u v

/-- The Kepler conjecture: no packing of unit balls has density greater than `π/√18`.

`Set.ncard` is the number of elements of a finite set (and 0 for an infinite set; the set here is
finite, because a packing has finitely many points in a bounded region). -/
def KeplerConjecture : Prop :=
  ∀ V : Set Space, Packing V →
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      ((V ∩ Metric.ball (0 : Space) r).ncard : ℝ) ≤ Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2

end Kepler
