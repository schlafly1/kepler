/-
Isomorphism of graphs as stated in HOL Light and Isabelle, and its equivalence with `Iso`.

Flyspeck (`tame_defs.hl`, `import_tame_classification.hl`) and Isabelle (`PlaneGraphIso.thy`) state
isomorphism with sets of faces and the quotient of a set by rotation:

    rotate1 [] = [] /\ rotate1 (x :: xs) = APPEND xs [x]
    rotate n xs = (ITER n rotate1) xs
    (__cong) f1 f2 <=> ?n. f2 = rotate n f1
    inj_on f s = (!x y. s x /\ s y /\ f x = f y ==> x = y)
    ( //// ) A f = IMAGE f A
    ( #?# ) f X = IMAGE f X
    is_pr_Hom phi Fs1 Fs2 = (((MAP phi) #?# Fs1) //// (__cong) = Fs2 //// (__cong))
    is_pr_Iso phi Fs1 Fs2 =
      (is_pr_Hom phi Fs1 Fs2 /\ inj_on phi (UNIONS (IMAGE (\f. set_of_list f) Fs1)))
    is_Iso phi Fs1 Fs2 = (is_pr_Iso phi Fs1 Fs2 \/ is_pr_Iso phi Fs1 (REVERSE #?# Fs2))
    is_iso phi Fs1 Fs2 = is_Iso phi (set_of_list Fs1) (set_of_list Fs2)
    iso_fgraph g1 g2 = (?phi. is_iso phi g1 g2)

The definitions of the namespace `Tame.HOL` below are these, with a set over `α` as a predicate
`α → Prop`.  `KeplerTame/Iso.lean` uses lists and bounded quantifiers instead, so that isomorphism
is decidable for a given vertex map.  The theorems `isIso_iff` and `isoFgraph_iff` show that the
two formulations are equivalent.
-/
import TameProofs.Cyclic
import KeplerTame.Iso

namespace Tame

namespace HOL

/-- A set as a predicate. -/
abbrev SetOf (α : Type) : Type := α → Prop

/-- `set_of_list`. -/
def setOfList {α : Type} (l : List α) : SetOf α := fun x => x ∈ l

/-- `IMAGE f A`. -/
def image {α β : Type} (f : α → β) (A : SetOf α) : SetOf β := fun y => ∃ x, A x ∧ y = f x

/-- `UNIONS S`. -/
def unions {α : Type} (S : SetOf (SetOf α)) : SetOf α := fun x => ∃ s, S s ∧ s x

/-- `A //// r = IMAGE r A`: the set of the classes `r x` for `x` in `A`. -/
def quot {α : Type} (A : SetOf α) (r : α → SetOf α) : SetOf (SetOf α) := image r A

/-- `inj_on`. -/
def injOn {α β : Type} (f : α → β) (s : SetOf α) : Prop := ∀ x y, s x ∧ s y ∧ f x = f y → x = y

/-- `rotate1`. -/
def rotate1 {α : Type} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

/-- `rotate n xs = (ITER n rotate1) xs`. -/
def rotate {α : Type} (n : Nat) (xs : List α) : List α := iter rotate1 n xs

/-- `__cong`. -/
def cong (f₁ f₂ : List Nat) : Prop := ∃ n, f₂ = rotate n f₁

/-- `is_pr_Hom`. -/
def isPrHom (φ : Nat → Nat) (Fs₁ Fs₂ : SetOf (List Nat)) : Prop :=
  quot (image (List.map φ) Fs₁) cong = quot Fs₂ cong

/-- `is_pr_Iso`. -/
def isPrIso (φ : Nat → Nat) (Fs₁ Fs₂ : SetOf (List Nat)) : Prop :=
  isPrHom φ Fs₁ Fs₂ ∧ injOn φ (unions (image (fun f => setOfList f) Fs₁))

/-- `is_Iso`. -/
def isIsoSet (φ : Nat → Nat) (Fs₁ Fs₂ : SetOf (List Nat)) : Prop :=
  isPrIso φ Fs₁ Fs₂ ∨ isPrIso φ Fs₁ (image List.reverse Fs₂)

/-- `is_iso`. -/
def isIso (φ : Nat → Nat) (Fs₁ Fs₂ : List (List Nat)) : Prop :=
  isIsoSet φ (setOfList Fs₁) (setOfList Fs₂)

/-- `iso_fgraph`. -/
def isoFgraph (g₁ g₂ : List (List Nat)) : Prop := ∃ φ : Nat → Nat, isIso φ g₁ g₂

end HOL

open HOL

/-! ### Rotation -/

theorem iter_succ' {α : Type} (f : α → α) : ∀ (n : Nat) (x : α), iter f (n + 1) x = iter f n (f x)
  | 0, _ => rfl
  | n + 1, x => by
    show f (iter f (n + 1) x) = f (iter f n (f x))
    rw [iter_succ' f n x]

theorem rot_rotate1 {α : Type} (xs : List α) : Rot xs (rotate1 xs) := by
  cases xs with
  | nil => exact Rot.refl _
  | cons a t => exact (Rot.refl (a :: t)).rotate1

theorem rot_rotate {α : Type} : ∀ (n : Nat) (xs : List α), Rot xs (rotate n xs)
  | 0, xs => Rot.refl xs
  | n + 1, xs => (rot_rotate n xs).trans (rot_rotate1 _)

theorem rotate_append {α : Type} : ∀ (p q : List α), rotate p.length (p ++ q) = q ++ p
  | [], q => by simp [rotate, iter]
  | a :: p, q => by
    have h := rotate_append p (q ++ [a])
    unfold rotate at *
    rw [List.length_cons, iter_succ']
    simpa [rotate1] using h

/-- `__cong` is the relation `Rot`. -/
theorem cong_iff_rot {xs ys : List Nat} : HOL.cong xs ys ↔ Rot xs ys := by
  constructor
  · rintro ⟨n, rfl⟩
    exact rot_rotate n xs
  · rintro ⟨p, q, rfl, rfl⟩
    exact ⟨p.length, (rotate_append p q).symm⟩

/-- `Cong`, the relation of `KeplerTame/Iso.lean`, is the relation `Rot`. -/
theorem Cong_iff_rot {xs ys : List Nat} : Cong xs ys ↔ Rot xs ys := by
  constructor
  · rintro ⟨n, _, rfl⟩
    by_cases h : xs.length ≤ 1
    · have e : xs.rotateLeft n = xs := by simp [List.rotateLeft, h]
      rw [e]
      exact Rot.refl _
    · have e : xs.rotateLeft n = xs.drop (n % xs.length) ++ xs.take (n % xs.length) := by
        simp [List.rotateLeft, h]
      rw [e]
      exact ⟨xs.take (n % xs.length), xs.drop (n % xs.length),
        (List.take_append_drop _ _).symm, rfl⟩
  · rintro ⟨p, q, rfl, rfl⟩
    cases p with
    | nil => exact ⟨0, by omega, by simp [List.rotateLeft]⟩
    | cons a p =>
      cases q with
      | nil => exact ⟨0, by omega, by simp [List.rotateLeft]⟩
      | cons b q =>
        have hlt : (a :: p).length < (a :: p ++ b :: q).length := by simp
        refine ⟨(a :: p).length, by omega, ?_⟩
        have h1 : ¬ (a :: p ++ b :: q).length ≤ 1 := by simp
        have e : (a :: p ++ b :: q).rotateLeft (a :: p).length =
            (a :: p ++ b :: q).drop (a :: p).length ++ (a :: p ++ b :: q).take (a :: p).length := by
          simp only [List.rotateLeft, h1, ite_false, Nat.mod_eq_of_lt hlt]
        rw [e, List.drop_left', List.take_left']
        all_goals rfl

theorem cong_iff_Cong {xs ys : List Nat} : HOL.cong xs ys ↔ Cong xs ys :=
  cong_iff_rot.trans Cong_iff_rot.symm

theorem cong_refl (xs : List Nat) : HOL.cong xs xs := cong_iff_rot.2 (Rot.refl xs)

/-- Rotation is an equivalence relation: congruent lists have the same class. -/
theorem cong_class_eq {xs ys : List Nat} (h : HOL.cong xs ys) : HOL.cong xs = HOL.cong ys := by
  funext zs
  apply propext
  rw [cong_iff_rot] at h
  rw [cong_iff_rot, cong_iff_rot]
  exact ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩

/-! ### Homomorphisms and isomorphisms -/

/-- `is_pr_Hom` on sets given by lists is `PrHom`. -/
theorem isPrHom_iff {φ : Nat → Nat} {S₁ S₂ : SetOf (List Nat)} {L₁ L₂ : Fgraph}
    (h₁ : ∀ l, S₁ l ↔ l ∈ L₁) (h₂ : ∀ l, S₂ l ↔ l ∈ L₂) :
    isPrHom φ S₁ S₂ ↔ PrHom φ L₁ L₂ := by
  constructor
  · intro h
    constructor
    · intro F hF
      have hc : quot (image (List.map φ) S₁) HOL.cong (HOL.cong (F.map φ)) :=
        ⟨F.map φ, ⟨F, (h₁ F).2 hF, rfl⟩, rfl⟩
      rw [show quot (image (List.map φ) S₁) HOL.cong = quot S₂ HOL.cong from h] at hc
      obtain ⟨F', hF', he⟩ := hc
      refine ⟨F', (h₂ F').1 hF', cong_iff_Cong.1 ?_⟩
      rw [he]
      exact cong_refl F'
    · intro F' hF'
      have hc : quot S₂ HOL.cong (HOL.cong F') := ⟨F', (h₂ F').2 hF', rfl⟩
      rw [← show quot (image (List.map φ) S₁) HOL.cong = quot S₂ HOL.cong from h] at hc
      obtain ⟨_, ⟨F, hF, rfl⟩, he⟩ := hc
      refine ⟨F, (h₁ F).1 hF, cong_iff_Cong.1 ?_⟩
      rw [← he]
      exact cong_refl F'
  · intro ⟨ha, hb⟩
    show quot (image (List.map φ) S₁) HOL.cong = quot S₂ HOL.cong
    funext c
    apply propext
    constructor
    · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
      obtain ⟨F', hF', hc⟩ := ha F ((h₁ F).1 hF)
      exact ⟨F', (h₂ F').2 hF', cong_class_eq (cong_iff_Cong.2 hc)⟩
    · rintro ⟨F', hF', rfl⟩
      obtain ⟨F, hF, hc⟩ := hb F' ((h₂ F').1 hF')
      exact ⟨F.map φ, ⟨F, (h₁ F).2 hF, rfl⟩, (cong_class_eq (cong_iff_Cong.2 hc)).symm⟩

/-- `inj_on` on the union of the vertex sets of the faces is `InjOnList` on the flattened list. -/
theorem injOn_iff {φ : Nat → Nat} {S₁ : SetOf (List Nat)} {L₁ : Fgraph}
    (h₁ : ∀ l, S₁ l ↔ l ∈ L₁) :
    injOn φ (unions (image (fun f => setOfList f) S₁)) ↔ InjOnList φ L₁.flatten := by
  have hmem : ∀ x, unions (image (fun f => setOfList f) S₁) x ↔ x ∈ L₁.flatten := by
    intro x
    rw [List.mem_flatten]
    constructor
    · rintro ⟨_, ⟨F, hF, rfl⟩, hx⟩
      exact ⟨F, (h₁ F).1 hF, hx⟩
    · rintro ⟨F, hF, hx⟩
      exact ⟨setOfList F, ⟨F, (h₁ F).2 hF, rfl⟩, hx⟩
  constructor
  · intro h u hu v hv e
    exact h u v ⟨(hmem u).2 hu, (hmem v).2 hv, e⟩
  · intro h x y ⟨hx, hy, e⟩
    exact h x ((hmem x).1 hx) y ((hmem y).1 hy) e

theorem isPrIso_iff {φ : Nat → Nat} {S₁ S₂ : SetOf (List Nat)} {L₁ L₂ : Fgraph}
    (h₁ : ∀ l, S₁ l ↔ l ∈ L₁) (h₂ : ∀ l, S₂ l ↔ l ∈ L₂) :
    isPrIso φ S₁ S₂ ↔ PrIso φ L₁ L₂ := by
  unfold isPrIso PrIso
  rw [isPrHom_iff h₁ h₂, injOn_iff h₁]

/-- For a given vertex map, the HOL Light `is_iso` is `IsIso`. -/
theorem isIso_iff (φ : Nat → Nat) (Fs₁ Fs₂ : Fgraph) : HOL.isIso φ Fs₁ Fs₂ ↔ IsIso φ Fs₁ Fs₂ := by
  have h₁ : ∀ l, setOfList Fs₁ l ↔ l ∈ Fs₁ := fun _ => Iff.rfl
  have h₂ : ∀ l, setOfList Fs₂ l ↔ l ∈ Fs₂ := fun _ => Iff.rfl
  have h₃ : ∀ l, image List.reverse (setOfList Fs₂) l ↔ l ∈ Fs₂.map List.reverse := by
    intro l
    rw [List.mem_map]
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨F, hF, rfl⟩
    · rintro ⟨F, hF, rfl⟩
      exact ⟨F, hF, rfl⟩
  unfold HOL.isIso isIsoSet IsIso
  rw [isPrIso_iff h₁ h₂, isPrIso_iff h₁ h₃]

/-- The HOL Light `iso_fgraph` is `Iso`. -/
theorem isoFgraph_iff (Fs₁ Fs₂ : Fgraph) : isoFgraph Fs₁ Fs₂ ↔ Iso Fs₁ Fs₂ := by
  unfold isoFgraph Iso
  exact ⟨fun ⟨φ, h⟩ => ⟨φ, (isIso_iff φ Fs₁ Fs₂).1 h⟩, fun ⟨φ, h⟩ => ⟨φ, (isIso_iff φ Fs₁ Fs₂).2 h⟩⟩

end Tame
