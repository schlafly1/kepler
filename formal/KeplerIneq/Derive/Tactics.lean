/-
Tactics and lemmas for the derivation of the records from the prepared inequalities.
-/
import KeplerIneq.Records
import KeplerIneq.Prep

namespace Flyspeck.Derive

open Flyspeck

/-- Close a goal that is an inequality, or a disjunction of inequalities, one of which follows
from the hypotheses by linear arithmetic (products of variables are treated as atoms). -/
syntax "close_disj" : tactic
macro_rules
  | `(tactic| close_disj) =>
    `(tactic| first | linarith | (apply Or.inl; close_disj) | (apply Or.inr; close_disj))

theorem sqrt8_nonneg : 0 ≤ sqrt8 := by
  unfold sqrt8 hsqrt
  simp [Real.sqrt_nonneg]

theorem sqrt8_mul_self : sqrt8 * sqrt8 = 8 := by
  unfold sqrt8 hsqrt
  simp

theorem sqrt8_eq : sqrt8 = Real.sqrt 8 := by
  unfold sqrt8 hsqrt
  simp

theorem sqrt8_gt : (2828/1000 : ℝ) < sqrt8 := by
  have h := sqrt8_mul_self
  have h0 := sqrt8_nonneg
  nlinarith

theorem sqrt8_lt : sqrt8 < (2829/1000 : ℝ) := by
  have h := sqrt8_mul_self
  have h0 := sqrt8_nonneg
  nlinarith

/-- Bounds of a variable of a prepared inequality from the bounds of the record: the variable
itself, or its square. -/
syntax "bnd " term : tactic
macro_rules
  | `(tactic| bnd $h) =>
    `(tactic| (constructor <;>
        nlinarith [($h).1, ($h).2, sqrt8_mul_self, sqrt8_nonneg, sqrt8_gt, sqrt8_lt]))

end Flyspeck.Derive
