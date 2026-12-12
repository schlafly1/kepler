/-
Tameness.
Port of `Tame.thy` (Bauer, Nipkow; AFP Flyspeck-Tame).  That file states that its definitions are
identical, up to inessential rearrangements, to Flyspeck's `text_formalization/tame/tame_defs.hl`.
-/
import KeplerTame.Graph

namespace Tame

def squanderTarget : Nat := 15410

/-- `a`. -/
def excessTCount : Nat := 6295

/-- `b p q`. -/
def squanderVertex (p q : Nat) : Nat :=
  if p = 0 ∧ q = 3 then 6177
  else if p = 0 ∧ q = 4 then 9696
  else if p = 1 ∧ q = 2 then 6557
  else if p = 1 ∧ q = 3 then 6176
  else if p = 2 ∧ q = 1 then 7967
  else if p = 2 ∧ q = 2 then 4116
  else if p = 2 ∧ q = 3 then 12846
  else if p = 3 ∧ q = 1 then 3106
  else if p = 3 ∧ q = 2 then 8165
  else if p = 4 ∧ q = 0 then 3466
  else if p = 4 ∧ q = 1 then 3655
  else if p = 5 ∧ q = 0 then 395
  else if p = 5 ∧ q = 1 then 11354
  else if p = 6 ∧ q = 0 then 6854
  else if p = 7 ∧ q = 0 then 14493
  else squanderTarget

/-- `d n`. -/
def squanderFace (n : Nat) : Nat :=
  if n = 3 then 0
  else if n = 4 then 2058
  else if n = 5 then 4819
  else if n = 6 then 7120
  else squanderTarget

/-! ### Admissible weight assignments -/

def admissible₁ (w : Face → Nat) (g : Graph) : Prop :=
  ∀ f ∈ g.faces, squanderFace f.vertices.length ≤ w f

def admissible₂ (w : Face → Nat) (g : Graph) : Prop :=
  ∀ v ∈ g.vertices, g.except v = 0 →
    squanderVertex (g.tri v) (g.quad v) ≤ listSum (g.facesAt v) w

def admissible₃ (w : Face → Nat) (g : Graph) : Prop :=
  ∀ v ∈ g.vertices, g.vertextype v = (5, 0, 1) →
    excessTCount ≤ listSum ((g.facesAt v).filter (fun f => f.vertices.length == 3)) w

def admissible (w : Face → Nat) (g : Graph) : Prop :=
  admissible₁ w g ∧ admissible₂ w g ∧ admissible₃ w g

/-! ### Tameness -/

def tame9a (g : Graph) : Prop := ∀ f ∈ g.faces, 3 ≤ f.vertices.length ∧ f.vertices.length ≤ 6

def tame10 (g : Graph) : Prop := 13 ≤ g.countVertices ∧ g.countVertices ≤ 15

def tame10ub (g : Graph) : Prop := g.countVertices ≤ 15

def tame11a (g : Graph) : Prop := ∀ v ∈ g.vertices, 3 ≤ g.degree v

def tame11b (g : Graph) : Prop :=
  ∀ v ∈ g.vertices, g.degree v ≤ (if g.except v = 0 then 7 else 6)

def tame12o (g : Graph) : Prop :=
  ∀ v ∈ g.vertices, g.except v ≠ 0 ∧ g.degree v = 6 → g.vertextype v = (5, 0, 1)

/-- There is an admissible weight assignment of total weight less than the target. -/
def tame13a (g : Graph) : Prop :=
  ∃ w : Face → Nat, admissible w g ∧ listSum g.faces w < squanderTarget

def tame (g : Graph) : Prop :=
  tame9a g ∧ tame10 g ∧ tame11a g ∧ tame11b g ∧ tame12o g ∧ tame13a g

instance (g : Graph) : Decidable (tame10 g) := by unfold tame10; infer_instance
instance (g : Graph) : Decidable (tame10ub g) := by unfold tame10ub; infer_instance
instance (g : Graph) : Decidable (tame11a g) := by unfold tame11a; infer_instance
instance (g : Graph) : Decidable (tame11b g) := by unfold tame11b; infer_instance
instance (g : Graph) : Decidable (tame12o g) := by unfold tame12o; infer_instance

end Tame
