/-
List functions used by the plane graph enumeration.
Port of `ListAux.thy` and `ListSum.thy` of the Isabelle development "Flyspeck I: Tame Graphs"
(G. Bauer, T. Nipkow), Archive of Formal Proofs, entry Flyspeck-Tame.

Isabelle's partial functions (`hd`, `last`, `!`, `the`, `minimal` on the empty list) are replaced by
total ones that return a default value where Isabelle's value is unspecified.
-/

namespace Tame

/-- `[a ..< b]`. -/
def upt (a b : Nat) : List Nat := List.range' a (b - a)

/-- `f ^^ n`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

/-- The successor of `x` in the list, `b` after the last element or if `x` does not occur. -/
def nextElem {α : Type} [DecidableEq α] : List α → α → α → α
  | [], b, _ => b
  | a :: as, b, x =>
    if x = a then (match as with | [] => b | a' :: _ => a') else nextElem as b x

/-- The first element at which `m` is minimal. -/
def minimal {α : Type} [Inhabited α] (m : α → Nat) : List α → α
  | [] => default
  | x :: xs =>
    if xs.isEmpty then x else
      let mxs := minimal m xs
      if m x ≤ m mxs then x else mxs

def minList : List Nat → Nat
  | [] => 0
  | x :: xs => if xs.isEmpty then x else min x (minList xs)

/-- Replace the first occurrence of `x` by the list `ys`. -/
def replace {α : Type} [DecidableEq α] (x : α) (ys : List α) : List α → List α
  | [] => []
  | z :: zs => if z = x then ys ++ zs else z :: replace x ys zs

/-- Apply `f` at the positions `ns`. -/
def mapAt {α : Type} [Inhabited α] : List Nat → (α → α) → List α → List α
  | [], _, as => as
  | n :: ns, f, as =>
    if n < as.length then mapAt ns f (as.set n (f (as.getD n default))) else mapAt ns f as

def splitAtRec {α : Type} [DecidableEq α] (c : α) : List α → List α → List α × List α
  | bs, [] => (bs, [])
  | bs, a :: as => if a = c then (bs, as) else splitAtRec c (bs ++ [a]) as

/-- The parts of the list before and after the first occurrence of `c`. -/
def splitAt {α : Type} [DecidableEq α] (c : α) (as : List α) : List α × List α :=
  splitAtRec c [] as

/-- The elements strictly between `ram₁` and `ram₂` in the cyclic list `vs`. -/
def between {α : Type} [DecidableEq α] (vs : List α) (ram₁ ram₂ : α) : List α :=
  let (pre₁, post₁) := splitAt ram₁ vs
  if ram₂ ∈ post₁ then (splitAt ram₂ post₁).1
  else post₁ ++ (splitAt ram₂ pre₁).1

def removeKey {α β : Type} [DecidableEq α] (a : α) (ps : List (α × β)) : List (α × β) :=
  ps.filter (fun p => a ≠ p.1)

def removeKeyList {α β : Type} [DecidableEq α] : List α → List (α × β) → List (α × β)
  | [], ps => ps
  | w :: ws, ps => removeKey w (removeKeyList ws ps)

theorem length_removeKeyList {α β : Type} [DecidableEq α] (ws : List α) (ps : List (α × β)) :
    (removeKeyList ws ps).length ≤ ps.length := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih => exact Nat.le_trans (List.length_filter_le _ _) ih

/-- `∑ x ∈ xs, f x` over a list. -/
def listSum {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

/-- The relation "`h` is reachable from `g` by repeatedly choosing an element of `f`"
(`g [f]→* h` in `RTranCl.thy`). -/
inductive RTranCl {α : Type} (f : α → List α) : α → α → Prop
  | refl (g : α) : RTranCl f g g
  | step {g g' h : α} : g' ∈ f g → RTranCl f g' h → RTranCl f g h

end Tame
