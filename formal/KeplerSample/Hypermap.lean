/-
Sample port: Flyspeck `text_formalization/hypermap/hypermap.hl`, lines 29-330
(definitions of hypermaps and orbits, and the first lemmas about powers of maps and orbits).

HOL Light's `f POWER n` is Lean's `f^[n]`, so the lemmas on `POWER` are Mathlib's lemmas on
`Function.iterate`; they are stated here to count them.
-/
import Mathlib

namespace Kepler.Sample
open Function Set

variable {α : Type*}

/-- HOL Light `p permutes s`. -/
def Permutes (p : α → α) (s : Set α) : Prop := (∀ x, x ∉ s → p x = x) ∧ Bijective p

/-- `res f s x = if x IN s then f x else x`. -/
noncomputable def res (f : α → α) (s : Set α) (x : α) : α := by
  classical exact if x ∈ s then f x else x

/-- `orbit_map f x = {(f POWER n) x | n >= 0}`. -/
def orbitMap (f : α → α) (x : α) : Set α := {y | ∃ n : ℕ, n ≥ 0 ∧ y = f^[n] x}

/-- The type `(A)hypermap`. -/
structure Hypermap (α : Type*) where
  dart : Set α
  edgeMap : α → α
  nodeMap : α → α
  faceMap : α → α
  finite_dart : dart.Finite
  edge_permutes : Permutes edgeMap dart
  node_permutes : Permutes nodeMap dart
  face_permutes : Permutes faceMap dart
  comp_eq : edgeMap ∘ nodeMap ∘ faceMap = id

namespace Hypermap
variable (H : Hypermap α)

/-- `hypermap_lemma`. -/
theorem hypermap_lemma : H.dart.Finite ∧ Permutes H.edgeMap H.dart ∧ Permutes H.nodeMap H.dart ∧
    Permutes H.faceMap H.dart ∧ H.edgeMap ∘ H.nodeMap ∘ H.faceMap = id :=
  ⟨H.finite_dart, H.edge_permutes, H.node_permutes, H.face_permutes, H.comp_eq⟩

def edge (x : α) : Set α := orbitMap H.edgeMap x
def node (x : α) : Set α := orbitMap H.nodeMap x
def face (x : α) : Set α := orbitMap H.faceMap x

def goOneStep (x y : α) : Prop := y = H.edgeMap x ∨ y = H.nodeMap x ∨ y = H.faceMap x

def isPath (p : ℕ → α) : ℕ → Prop
  | 0 => True
  | n + 1 => isPath p n ∧ H.goOneStep (p n) (p (n + 1))

def isInComponent (x y : α) : Prop := ∃ (p : ℕ → α) (n : ℕ), p 0 = x ∧ p n = y ∧ H.isPath p n
def combComponent (x : α) : Set α := {y | H.isInComponent x y}
def setPartComponents (D : Set α) : Set (Set α) := {c | ∃ x ∈ D, c = H.combComponent x}
def setOfComponents : Set (Set α) := H.setPartComponents H.dart

end Hypermap

def setOfOrbits (D : Set α) (f : α → α) : Set (Set α) := {o | ∃ x ∈ D, o = orbitMap f x}
noncomputable def numberOfOrbits (D : Set α) (f : α → α) : ℕ := (setOfOrbits D f).ncard

namespace Hypermap
variable (H : Hypermap α)

def edgeSet : Set (Set α) := setOfOrbits H.dart H.edgeMap
def nodeSet : Set (Set α) := setOfOrbits H.dart H.nodeMap
def faceSet : Set (Set α) := setOfOrbits H.dart H.faceMap
noncomputable def numberOfEdges : ℕ := H.edgeSet.ncard
noncomputable def numberOfNodes : ℕ := H.nodeSet.ncard
noncomputable def numberOfFaces : ℕ := H.faceSet.ncard
noncomputable def numberOfComponents : ℕ := H.setOfComponents.ncard

def Plain : Prop := H.edgeMap ∘ H.edgeMap = id
def Planar : Prop :=
  H.numberOfNodes + H.numberOfEdges + H.numberOfFaces = H.dart.ncard + 2 * H.numberOfComponents
def Simple : Prop := ∀ x ∈ H.dart, H.node x ∩ H.face x = {x}
def dartDegenerate (x : α) : Prop := H.edgeMap x = x ∨ H.nodeMap x = x ∨ H.faceMap x = x
def dartNondegenerate (x : α) : Prop := H.edgeMap x ≠ x ∧ H.nodeMap x ≠ x ∧ H.faceMap x ≠ x
def IsEdgeNondegenerate : Prop := ∀ x ∈ H.dart, H.edgeMap x ≠ x
def IsNodeNondegenerate : Prop := ∀ x ∈ H.dart, H.nodeMap x ≠ x
def IsFaceNondegenerate : Prop := ∀ x ∈ H.dart, H.faceMap x ≠ x

end Hypermap

/-! ### Lemmas -/

theorem lemma_two_series_eq (p q : ℕ → α) (n : ℕ) (h : ∀ i ≤ n, p i = q i) :
    {x | ∃ i ≤ n, x = p i} = {x | ∃ i ≤ n, x = q i} := by
  ext x; constructor <;> rintro ⟨i, hi, rfl⟩ <;> exact ⟨i, hi, by simp [h i hi]⟩

theorem lemma_add_one_assumption (P : ℕ → Prop) (n : ℕ) :
    (∀ i ≤ n + 1, P i) ↔ (∀ i ≤ n, P i) ∧ P (n + 1) := by
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega), h _ le_rfl⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · exact h1 i (by omega)
    · obtain rfl : i = n + 1 := by omega
      exact h2

theorem lemma_sub_part (P : ℕ → Prop) (n m : ℕ) (h : (∀ i ≤ n, P i) ∧ m ≤ n) : ∀ i ≤ m, P i :=
  fun i hi => h.1 i (hi.trans h.2)

theorem Permutes.inverse_comp [Nonempty α] {p : α → α} {s : Set α} (h : Permutes p s) :
    invFun p ∘ p = id ∧ p ∘ invFun p = id :=
  ⟨funext (leftInverse_invFun h.2.1), funext (rightInverse_invFun h.2.2)⟩

theorem LEFT_INVERSE_EQUATION [Nonempty α] (s : Set α) (u v w : α → α) (hu : Permutes u s) (h : u ∘ v = w) :
    v = invFun u ∘ w := by
  rw [← h, ← comp_assoc, hu.inverse_comp.1, id_comp]

theorem RIGHT_INVERSE_EQUATION [Nonempty α] (s : Set α) (u v w : α → α) (hv : Permutes v s) (h : u ∘ v = w) :
    u = w ∘ invFun v := by
  rw [← h, comp_assoc, hv.inverse_comp.2, comp_id]

theorem iterate_orbit {s : Set α} {u : α → α} (hu : Permutes u s) (n : ℕ) {x : α} (hx : x ∈ s) :
    u^[n] x ∈ s := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    by_contra hc
    have h1 := hu.1 _ hc
    rw [hu.2.1 h1] at hc
    exact hc ih

theorem orbit_subset {s : Set α} {u : α → α} (hu : Permutes u s) {x : α} (hx : x ∈ s) :
    orbitMap u x ⊆ s := by
  rintro y ⟨n, -, rfl⟩; exact iterate_orbit hu n hx

theorem COM_POWER (n : ℕ) (f : α → α) : f^[n + 1] = f ∘ f^[n] := iterate_succ' f n
theorem COM_POWER_FUNCTION (f : α → α) (x : α) (n : ℕ) : f (f^[n] x) = f^[n + 1] x :=
  (iterate_succ_apply' f n x).symm
theorem POWER_FUNCTION (f : α → α) (x : α) (n : ℕ) : f^[n] (f x) = f^[n + 1] x :=
  (iterate_succ_apply f n x).symm
theorem addition_exponents (m n : ℕ) (f : α → α) : f^[m + n] = f^[m] ∘ f^[n] := iterate_add f m n
theorem multiplication_exponents (m n : ℕ) (f : α → α) : f^[m * n] = (f^[n])^[m] := by
  rw [Nat.mul_comm]; exact iterate_mul f n m
theorem power_map_fix_point (n : ℕ) (f : α → α) (x : α) (h : f^[n] x = x) (m : ℕ) :
    f^[m * n] x = x := by
  rw [multiplication_exponents]; exact iterate_fixed h m
theorem lemma_add_exponent_function (p : α → α) (m n : ℕ) (x : α) :
    p^[m + n] x = p^[m] (p^[n] x) := iterate_add_apply p m n x

theorem in_orbit_lemma (f : α → α) (n : ℕ) (x y : α) (h : y = f^[n] x) : y ∈ orbitMap f x :=
  ⟨n, Nat.zero_le n, h⟩
theorem lemma_in_orbit (f : α → α) (n : ℕ) (x : α) : f^[n] x ∈ orbitMap f x :=
  in_orbit_lemma f n x _ rfl

theorem orbit_one_point (f : α → α) (x : α) : f x = x ↔ orbitMap f x = {x} := by
  constructor
  · intro h
    ext y
    constructor
    · rintro ⟨n, -, rfl⟩; exact iterate_fixed h n
    · rintro rfl; exact lemma_in_orbit f 0 y
  · intro h
    have := lemma_in_orbit f 1 x
    rw [h] at this
    exact this

theorem lemma_orbit_finite (s : Set α) (p : α → α) (x : α) (hs : s.Finite) (hp : Permutes p s) :
    (orbitMap p x).Finite := by
  by_cases hx : x ∈ s
  · exact hs.subset (orbit_subset hp hx)
  · rw [(orbit_one_point p x).1 (hp.1 x hx)]; exact finite_singleton x

theorem orbit_cyclic (f : α → α) (m : ℕ) (x : α) (hm : m ≠ 0) (h : f^[m] x = x) :
    orbitMap f x = {y | ∃ k < m, y = f^[k] x} := by
  ext y
  constructor
  · rintro ⟨n, -, rfl⟩
    refine ⟨n % m, Nat.mod_lt n (Nat.pos_of_ne_zero hm), ?_⟩
    conv_lhs => rw [← Nat.mod_add_div n m, iterate_add_apply, Nat.mul_comm,
      power_map_fix_point m f x h]
  · rintro ⟨k, -, rfl⟩; exact lemma_in_orbit f k x

theorem power_permutation {s : Set α} {p : α → α} (hp : Permutes p s) (n : ℕ) :
    Permutes p^[n] s :=
  ⟨fun x hx => iterate_fixed (hp.1 x hx) n, hp.2.iterate n⟩

theorem inverse_function [Nonempty α] (s : Set α) (p : α → α) (x y : α) (hp : Permutes p s) (h : p x = y) :
    x = invFun p y := by
  rw [← h]; exact (congrFun hp.inverse_comp.1 x).symm

end Kepler.Sample
