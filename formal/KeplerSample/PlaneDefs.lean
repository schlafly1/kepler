/-
Sample port, stage 1 of `restricted_hypermaps_are_planegraphs_v4` (`tame/reduction1.hl` to
`tame/reduction5.hl`): the definitions of `tame/tame_defs2.hl` on marked lists, and the
statements of the two assumptions of `restricted_hypermaps_are_planegraphs_reduction1`.

* lists of darts: `indexf`, `rotateTo`, `FLast`, `OneStepList`, `LoopList`, `ContourList`,
  `NormalList`, `parts`, `core`, `quotientList`, `FinalList`, `finalDartList`, `IsoList`;
* the transformation of a normal family: `splitNormalList`, `lM`, `lY`, `lP`, `lZ`,
  `transformList`, `ntrans`, `rtrans`, `ytrans`, `ztrans`, `ftrans`, `mtrans`, `transformCount`;
* marked lists: `sList`, `SFlagList`, `FlagList`, `MatchQuotientList`, `PremarkedList`,
  `MarkedList`, `newvertex`, `NewvertexPrepped`, `loopChoice2`;
* `TransformAssumption` (`transform_assumption_v2`) and `GeneratePolygonReduction`
  (`generatePolygon_reduction_v7`), the two assumptions of
  `restricted_hypermaps_are_planegraphs_reduction1`.  They are stated here and not proved.

Nothing is proved in this file.

Where HOL Light's value is unspecified a default is taken: `min_num` of the empty set is `0`
(`sInf`), `LAST []` is `default`, and `partition_into_atom0` with an empty first part starts a
new part.  The functions `betwn`, `replace`, `split_at`, `minimalFace`, `minimalVertex` are
`Tame.between`, `Tame.replace`, `Tame.splitAt`, `Tame.minimalFace`, `Tame.minimalVertex`.
-/
import KeplerSample.Chain

namespace Kepler.Sample
open Set Function

section defs
variable {β : Type} [DecidableEq β]

/-- `indexf`. -/
def indexf (x y : β) (s : List β) : ℕ :=
  if x ∈ s ∧ y ∈ s then (s.idxOf y + (s.length - s.idxOf x)) % s.length else s.length

/-- `rotate_to`. -/
def rotateTo (vs : List β) (v : β) : List β :=
  v :: ((Tame.splitAt v vs).2 ++ (Tame.splitAt v vs).1)

/-- `f_last`. -/
def FLast [Inhabited β] (L : List (List β)) (s : List (β × β)) : Prop :=
  nextEl s (s.getLastD default) = fList L (s.getLastD default)

/-- `one_step_list`. -/
def OneStepList (L : List (List β)) (x y : β × β) : Prop :=
  y = fList L x ∨ y = fList L (eList x)

/-- `loop_list`. -/
def LoopList (L : List (List β)) (s : List (β × β)) : Prop :=
  ∀ x ∈ s, x ∈ listOfDarts L ∧ OneStepList L x (nextEl s x)

/-- `contour_list`. -/
def ContourList (L : List (List β)) (s : List (β × β)) : Prop :=
  (∀ x ∈ s, x ∈ listOfDarts L) ∧
    ∀ (i : ℕ) (h : i + 1 < s.length), OneStepList L (s[i]'(Nat.lt_of_succ_lt h)) s[i + 1]

/-- `normal_list`. -/
def NormalList [Inhabited β] (L : List (List β)) (N : List (List (β × β))) : Prop :=
  N.flatten.Nodup ∧ (∀ s ∈ N, s ≠ []) ∧ (∀ s ∈ N, FLast L s) ∧ (∀ s ∈ N, LoopList L s) ∧
    ∀ d ∈ N.flatten, (hypermapOfList L).node d ⊆ {x | x ∈ N.flatten}

/-- `partition_into_atom0`. -/
def partitionIntoAtom0 (n : β → β) : List (List β) → List β → List (List β)
  | acc, [] => acc
  | [], r :: rs => partitionIntoAtom0 n [[r]] rs
  | [] :: as, r :: rs => partitionIntoAtom0 n ([r] :: [] :: as) rs
  | (h :: t) :: as, r :: rs =>
    if n r = h then partitionIntoAtom0 n ((r :: h :: t) :: as) rs
    else partitionIntoAtom0 n ([r] :: (h :: t) :: as) rs

/-- `partition_into_atom`. -/
def partitionIntoAtom (n : β → β) (r : List β) : List (List β) :=
  partitionIntoAtom0 n [] r.reverse

/-- `parts`: the atoms of the list of darts `r`. -/
noncomputable def parts (L : List (List β)) (r : List (β × β)) : List (List (β × β)) :=
  partitionIntoAtom (fList L ∘ eList) r

/-- `core`. -/
noncomputable def core [Inhabited β] (L : List (List β)) (r : List (β × β)) : List β :=
  (parts L r).map fun p => (p.headD default).1

/-- `quotient_list` (with `core_list`). -/
noncomputable def quotientList [Inhabited β] (L : List (List β)) (N : List (List (β × β))) :
    List (List β) :=
  N.map (core L)

/-- `final_list`. -/
def FinalList (L : List (List β)) (r : List (β × β)) : Prop := ∀ d ∈ r, fList L d = nextEl r d

open Classical in
/-- `final_dart_list`. -/
noncomputable def finalDartList (L : List (List β)) (N : List (List (β × β))) : List (β × β) :=
  (N.filter fun r => decide (FinalList L r)).flatten

/-- `iso_list`. -/
def IsoList {γ : Type} (L : List (List β)) (N : List (List (β × β))) (L' : List (List γ))
    (N' : List (List (γ × γ))) : Prop :=
  ∃ φ : β → γ, InjOn φ (elementsOfList L) ∧ L' = L.map (List.map φ) ∧
    N' = N.map (List.map fun u => (φ u.1, φ u.2))

/-! ### The transformation of a normal family -/

/-- `split_normal_list`. -/
noncomputable def splitNormalList (L : List (List β)) (r f : List (β × β)) (ram1 ram2 : β × β) :
    List (β × β) × List (β × β) :=
  let ram1' := nextEl r ram1
  let ram2' := nextEl r ram2
  let sz : β → ℕ := fun x => L.flatten.count x
  let nd : β × β → List (β × β) := fun x => (Tame.upt 1 (sz x.1)).map fun i => (nList L)^[i] x
  let new2 := Tame.between f ram1 ram2'
  let new1 := (new2.map nd).flatten
  let f1 := [ram1'] ++ (Tame.between r ram1' ram2 ++ [ram2])
  let f2 := [ram2'] ++ (Tame.between r ram2' ram1 ++ [ram1])
  (new1.reverse ++ f1, f2 ++ new2)

/-- `l'm`. -/
noncomputable def lM (L : List (List β)) (r : List (β × β)) (x : β × β) : ℕ :=
  sInf {m | (nextEl r)^[m + 2] x ≠ fList L ((nextEl r)^[m + 1] x)}

/-- `l'y`. -/
noncomputable def lY (L : List (List β)) (r : List (β × β)) (x : β × β) : β × β :=
  (fList L)^[lM L r x + 1] x

/-- `l'p`. -/
noncomputable def lP (L : List (List β)) (N : List (List (β × β))) (r : List (β × β))
    (x : β × β) : ℕ :=
  sInf {p | (fList L)^[p + 1] (lY L r x) ∈ N.flatten}

/-- `l'z`. -/
noncomputable def lZ (L : List (List β)) (N : List (List (β × β))) (r : List (β × β))
    (x : β × β) : β × β :=
  (fList L)^[lP L N r x + 1] (lY L r x)

open Classical in
/-- `transform_list`. -/
noncomputable def transformList (L : List (List β)) (x : β × β)
    (Nr : List (List (β × β)) × List (β × β)) : List (List (β × β)) × List (β × β) :=
  let N := Nr.1
  let r := Nr.2
  let y := lY L r x
  let z := lZ L N r x
  let ram2 := prevEl r z
  let f := findFace L y
  let split := splitNormalList L r f y ram2
  let N' := Tame.replace r [split.2] N ++ [split.1]
  if FinalList L r then (N, r) else (N', split.2)

/-- `ntrans`. -/
noncomputable def ntrans (L : List (List β)) (N : List (List (β × β))) (r : List (β × β))
    (x : β × β) (i : ℕ) : List (List (β × β)) :=
  ((transformList L x)^[i] (N, r)).1

/-- `rtrans`. -/
noncomputable def rtrans (L : List (List β)) (N : List (List (β × β))) (r : List (β × β))
    (x : β × β) (i : ℕ) : List (β × β) :=
  ((transformList L x)^[i] (N, r)).2

/-- `ytrans`. -/
noncomputable def ytrans (L : List (List β)) (N : List (List (β × β))) (r : List (β × β))
    (x : β × β) (i : ℕ) : β × β :=
  lY L (rtrans L N r x i) x

/-- `ztrans`. -/
noncomputable def ztrans (L : List (List β)) (N : List (List (β × β))) (r : List (β × β))
    (x : β × β) (i : ℕ) : β × β :=
  lZ L (ntrans L N r x i) (rtrans L N r x i) x

/-- `ftrans`. -/
noncomputable def ftrans (L : List (List β)) (N : List (List (β × β))) (r : List (β × β))
    (x : β × β) (i : ℕ) : β :=
  if i = 0 then x.2 else (ztrans L N r x (i - 1)).1

/-- `mtrans`. -/
noncomputable def mtrans (L : List (List β)) (N : List (List (β × β))) (r : List (β × β))
    (x : β × β) (i : ℕ) : ℕ :=
  lM L (rtrans L N r x i) x

/-- `transform_count`. -/
noncomputable def transformCount (L : List (List β)) (N : List (List (β × β)))
    (r : List (β × β)) (x : β × β) : ℕ :=
  sInf {i | FinalList L (rtrans L N r x i)}

/-! ### Marked lists -/

/-- `s_list`. -/
noncomputable def sList (L : List (List β)) (r : List (β × β)) (d : β × β) : List (β × β) :=
  (List.range' 1 (lM L r d)).map fun i => (fList L)^[i] d

/-- The first condition of `flag_list` and `s_flag_list`: two final darts are joined by a
contour in the final darts. -/
def FinalConnected (L : List (List β)) (N : List (List (β × β))) : Prop :=
  ∀ u ∈ finalDartList L N, ∀ v ∈ finalDartList L N,
    ∃ s : List (β × β), ContourList L s ∧ s ≠ [] ∧ s.head? = some u ∧ s.getLast? = some v ∧
      ∀ d ∈ s, d ∈ finalDartList L N

/-- `s_flag_list`. -/
def SFlagList (L : List (List β)) (N : List (List (β × β))) (r : List (β × β)) (x : β × β) :
    Prop :=
  FinalConnected L N ∧
    ∀ (r' p : List (β × β)) (y : β × β), p.getLast? = some y → p ∈ parts L r' → r' ∈ N →
      ¬ FinalList L r' → y ∉ sList L r x → eList y ∈ sList L r x ++ finalDartList L N

/-- `flag_list`. -/
def FlagList (L : List (List β)) (N : List (List (β × β))) : Prop :=
  FinalConnected L N ∧
    ∀ (r' p : List (β × β)) (y : β × β), p.getLast? = some y → p ∈ parts L r' → r' ∈ N →
      ¬ FinalList L r' → eList y ∈ finalDartList L N

/-- `match_quotient_list`. -/
def MatchQuotientList (g : Tame.Graph) (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) : Prop :=
  (∀ f ∈ g.finals, listPairs f.vertices ∈ N ∧ FinalList L (listPairs f.vertices)) ∧
    Tame.fgraph g = quotientList L N

/-- The conditions "simple" and "nodes nondegenerate" on a list of faces: `all uniq qs` and
`all (\v. sizel (filter (MEM v) qs) > 1) (flatten qs)`. -/
def SimpleList (qs : List (List β)) : Prop :=
  (∀ l ∈ qs, l.Nodup) ∧ ∀ v ∈ qs.flatten, 1 < (qs.filter fun l => decide (v ∈ l)).length

/-- `premarked_list`. -/
def PremarkedList (g : Tame.Graph) (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) : Prop :=
  NormalList L N ∧ MatchQuotientList g L N ∧ FlagList L N ∧ SimpleList (Tame.fgraph g)

/-- `marked_list`. -/
def MarkedList [Inhabited β] (L : List (List β)) (N : List (List (β × β))) (r : List (β × β))
    (x : β × β) : Prop :=
  (hypermapOfList L).IsRestricted ∧ NormalList L N ∧ r ∈ N ∧ x ∈ r ∧
    SimpleList (quotientList L N) ∧ nextEl r x = fList L x ∧
    FinalList L (findList N (eList x)) ∧ (FinalList L r → FlagList L N) ∧
    (¬ FinalList L r → SFlagList L N r x)

/-- `transform_assumption_v2`.  Not proved here. -/
def TransformAssumption [Inhabited β] (L : List (List β)) : Prop :=
  ∀ (N : List (List (β × β))) (r : List (β × β)) (x : β × β),
    GoodList L ∧ GoodListNodes L ∧ MarkedList L N r x →
      MarkedList L (ntrans L N r x 1) (rtrans L N r x 1) x

/-- `newvertex`. -/
noncomputable def newvertex (L : List (List β)) (r : List (β × β)) (x : β × β) : List β :=
  ((rotateTo (findFace L x) x).filter fun d => decide (d ∉ r)).map Prod.fst

/-- `newvertex_prepped`. -/
def NewvertexPrepped (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ))
    (x : ℕ × ℕ) : Prop :=
  FinalList L r ∨
    newvertex L r x =
      List.range' ((N.flatten.map Prod.fst).dedup.length) (newvertex L r x).length

/-- `contour_list_connected_v2`. -/
def ContourListConnected (L : List (List β)) (X : Set (β × β)) (u v : β × β) : Prop :=
  ∃ s : List (β × β), s ≠ [] ∧ s.head? = some u ∧ s.getLast? = some v ∧ ContourList L s ∧
    ∀ d ∈ s, d ∈ X

/-- `loop_choice2`. -/
noncomputable def loopChoice2 (g : Tame.Graph) (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) :
    List (ℕ × ℕ) × (ℕ × ℕ) :=
  let f := Tame.minimalFace g.nonFinals
  let w := Tame.minimalVertex g f
  let v := prevEl f.vertices w
  let d := (v, w)
  let r := findList N d
  (r, (findList (parts L r) d).getLastD default)

/-- `planegraphP`. -/
def PlanegraphP (p : ℕ) (g : Tame.Graph) : Prop := Tame.RTranCl (Tame.nextPlane p) (Tame.Seed p) g

/-- `generatePolygon_reduction_v7`.  Not proved here. -/
def GeneratePolygonReduction : Prop :=
  ∀ (L : List (List ℕ)) (N N' : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v k : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    GoodList L ∧ GoodListNodes L ∧ (hypermapOfList L).IsRestricted ∧ NewvertexPrepped L N r x ∧
      MarkedList L N r x ∧ ¬ FinalList L r ∧ MatchQuotientList g L N ∧ g.final ≠ true ∧
      PlanegraphP p g ∧ goodFaces g ∧ {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g) ∧
      p = (L.map List.length).foldr max 0 - 3 ∧ fs = g.nonFinals ∧ f = Tame.minimalFace fs ∧
      v = Tame.minimalVertex g f ∧ (r, x) = loopChoice2 g L N ∧ k = transformCount L N r x ∧
      N' = ntrans L N r x k →
    ∃ (g' : Tame.Graph) (i : ℕ), MatchQuotientList g' L N' ∧ 3 ≤ i ∧ i ≤ Tame.maxGon p ∧
      goodFaces g' ∧ {v | v ∈ g'.vertices} = elementsOfList (Tame.fgraph g') ∧
      g' ∈ Tame.generatePolygon i v f g

end defs

end Kepler.Sample
