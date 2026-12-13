/-
The nonlinear inequalities of Flyspeck: conventions and the definitions written by hand.

`Functions.lean` and `Records.lean` are generated from the HOL Light sources of Flyspeck by
`scripts/mk_nonlinear.py`.  The translation keeps the HOL Light terms as they are:

* real numbers are `ℝ`; `&n` and `#d.ddd` are rational literals; `x pow n` is `x ^ n`;
* `sqrt` is `hsqrt` below, HOL Light's square root, which is odd: `sqrt (-x) = -sqrt x`
  (`sqrt x = @y. real_sgn y = real_sgn x /\ y pow 2 = abs x`, `Multivariate/misc.ml`).
  Mathlib's `Real.sqrt` is `0` on negative numbers;
* `atn`, `cos`, `sin` are `Real.arctan`, `Real.cos`, `Real.sin`;
* `acs`, `asn` are `Real.arccos`, `Real.arcsin`.  HOL Light defines them as the real parts of the
  complex functions; both systems give the usual function on `[-1, 1]`;
* `log` is `Real.log`.  HOL Light's `log y = @x. exp x = y` is not specified for `y ≤ 0`;
* `x / 0 = 0` and `inv 0 = 0` in both systems;
* `let` is expanded;
* a function of six variables has type `F6`, and HOL Light's overloaded `+`, `-`, `*`, `/` on such
  functions (`add6`, `sub6`, `mul6`, `div6`) are the pointwise operations of Mathlib;
* `if` uses classical decidability.

The definitions below are those that the generator does not translate, because they are recursive
or bind a tuple.
-/
import Mathlib

namespace Flyspeck

/-- A function of six real variables. -/
abbrev F6 : Type := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

/-- HOL Light's `sqrt`: `sqrt x = @y. real_sgn y = real_sgn x /\ y pow 2 = abs x`. -/
noncomputable def hsqrt (x : ℝ) : ℝ := if 0 ≤ x then Real.sqrt x else -Real.sqrt (-x)

/-- HOL Light (`sphere.hl`):

    (!c. ineq [] c <=> c) /\
    (!a x b xs c. ineq (CONS (a,x,b) xs) c <=> a <= x /\ x <= b ==> ineq xs c) -/
def ineq : List (ℝ × ℝ × ℝ) → Prop → Prop
  | [], c => c
  | (a, x, b) :: xs, c => a ≤ x ∧ x ≤ b → ineq xs c

/-- HOL Light (`sphere.hl`):

    atn2(x,y) = if ( abs y < x ) then atn(y / x) else
      (if (&0 < y) then ((pi / &2) - atn(x / y)) else
      (if (y < &0) then (-- (pi/ &2) - atn (x / y)) else ( pi ))) -/
noncomputable def atn2 (p : ℝ × ℝ) : ℝ :=
  if |p.2| < p.1 then Real.arctan (p.2 / p.1)
  else if 0 < p.2 then Real.pi / 2 - Real.arctan (p.1 / p.2)
  else if p.2 < 0 then -(Real.pi / 2) - Real.arctan (p.1 / p.2)
  else Real.pi

/-- HOL Light (`nonlin_def.hl`): `uni (f,x) x1 x2 x3 x4 x5 x6 = f (x x1 x2 x3 x4 x5 x6)`. -/
def uni (p : (ℝ → ℝ) × F6) : F6 := fun x1 x2 x3 x4 x5 x6 => p.1 (p.2 x1 x2 x3 x4 x5 x6)

/-- HOL Light (`sphere.hl`):

    abc_of_quadratic f =
      let c = f (&0) in let p = f (&1) in let n = f (-- &1) in
      ((p + n)/(&2) - c, (p -n)/(&2), c) -/
noncomputable def abc_of_quadratic (f : ℝ → ℝ) : ℝ × ℝ × ℝ :=
  ((f 1 + f (-1)) / 2 - f 0, (f 1 - f (-1)) / 2, f 0)

/-- HOL Light (`sphere.hl`):

    quadratic_root_plus (a, b, c) = ( -- b + sqrt(b pow 2 - &4 * a * c))/ (&2 * a) -/
noncomputable def quadratic_root_plus (p : ℝ × ℝ × ℝ) : ℝ :=
  (-p.2.1 + hsqrt (p.2.1 ^ 2 - 4 * p.1 * p.2.2)) / (2 * p.1)

/-- HOL Light (`sphere.hl`): `pathL (a,b) = (a,(a+b)/ &2)`. -/
noncomputable def pathL (p : ℝ × ℝ) : ℝ × ℝ := (p.1, (p.1 + p.2) / 2)

/-- HOL Light (`sphere.hl`): `pathR (a,b) = ((a+b)/ &2,b)`. -/
noncomputable def pathR (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2) / 2, p.2)

end Flyspeck
