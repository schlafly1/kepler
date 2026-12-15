/-
Sample port: stable constraint systems (`local/appendix.hl`), the definitions that the proof of
the main estimate `JEJTVGB` is stated with.

* `Scs` is the type `scs_v39`: a number `k` of nodes, a constant `d`, four periodic functions
  `a ≤ am ≤ bm ≤ b` that bound the distances `dist (vv i) (vv j)`, and the markings `J`, `lo`,
  `hi`, `str`;
* `BBs s` is the set of the configurations `vv : ℕ → Space` of `s`, `taustar s vv` the function
  to minimize, and `MMs s` the set of the minimizers with `taustar s vv < 0`;
* `scsArrow S₁ S₂` (`scs_arrow_v39`): if some system of `S₁` has a minimizer, then some system
  of `S₂` has one;
* the initial systems `scs_6I1`, ..., the intermediate systems `scs_5M1`, ..., and the terminal
  systems `scs_6T1`, ...

HOL Light's type is the type of all tuples of these ten components, so a structure is the same
thing.  `min_num` of the empty set is unspecified in HOL Light and is `0` here (`sInf`).
`sInitList` is the list as `s_init_list_alt` (`local/JOTSWIX.hl`) gives it.
-/
import KeplerSample.Mqmsmab

namespace Kepler.Sample
open Set Function Real

/-- `cstab = 3.01`. -/
noncomputable def cstab : ℝ := 3.01

/-- `periodic f n`. -/
def periodic {γ : Type*} (f : ℕ → γ) (n : ℕ) : Prop := ∀ i, f (i + n) = f i

/-- `periodic2 f k`. -/
def periodic2 {γ : Type*} (f : ℕ → ℕ → γ) (k : ℕ) : Prop :=
  ∀ i j, f (i + k) j = f i j ∧ f i (j + k) = f i j

/-- The type `scs_v39`. -/
structure Scs where
  k : ℕ
  d : ℝ
  a : ℕ → ℕ → ℝ
  am : ℕ → ℕ → ℝ
  bm : ℕ → ℕ → ℝ
  b : ℕ → ℕ → ℝ
  J : ℕ → ℕ → Prop
  lo : ℕ → Prop
  hi : ℕ → Prop
  str : ℕ → Prop

namespace Scs

/-- `is_scs_v39 s`. -/
def IsScs (s : Scs) : Prop :=
  s.d < 0.9 ∧ 3 ≤ s.k ∧ s.k ≤ 6 ∧ periodic s.lo s.k ∧ periodic s.hi s.k ∧ periodic s.str s.k ∧
    periodic s.str s.k ∧ periodic2 s.a s.k ∧ periodic2 s.am s.k ∧ periodic2 s.bm s.k ∧
    periodic2 s.b s.k ∧ periodic2 s.J s.k ∧
    (∀ i j, s.a i j = s.a j i ∧ s.am i j = s.am j i ∧ s.bm i j = s.bm j i ∧ s.b i j = s.b j i ∧
      s.J i j = s.J j i) ∧
    (∀ i j, s.a i j ≤ s.am i j ∧ s.am i j ≤ s.bm i j ∧ s.bm i j ≤ s.b i j) ∧
    (∀ i, s.a i i = 0) ∧
    (∀ i j, i < s.k ∧ j < s.k ∧ i ≠ j → 2 ≤ s.a i j) ∧
    (∀ i, s.k = 3 → s.b i (i + 1) < 4) ∧
    (∀ i, 3 < s.k → s.b i (i + 1) ≤ cstab) ∧
    (∀ i j, s.J i j → j % s.k = (i + 1) % s.k ∨ i % s.k = (j + 1) % s.k) ∧
    (∀ i j, s.J i j → s.a i j = Flyspeck.sqrt8 ∧ s.b i j = cstab) ∧
    {i | i < s.k ∧ (2 * h0 < s.b i (i + 1) ∨ 2 < s.a i (i + 1))}.ncard + s.k ≤ 6

/-- `unadorned_v39 s`. -/
def Unadorned (s : Scs) : Prop :=
  s.lo = (fun _ => False) ∧ s.hi = (fun _ => False) ∧ s.str = (fun _ => False) ∧ s.a = s.am ∧
    s.b = s.bm

/-- `is_ear_v39 s`. -/
def IsEar (s : Scs) : Prop :=
  s.IsScs ∧ s.Unadorned ∧ s.k = 3 ∧ s.d = 0.11 ∧ (∀ i, s.b i i = 0) ∧
    ∃ i, {i | i < 3 ∧ s.J i (i + 1)} = {i} ∧ s.a i (i + 1) = Flyspeck.sqrt8 ∧
      s.b i (i + 1) = cstab ∧
      ∀ j, j < 3 ∧ j ≠ i → s.a j (j + 1) = 2 ∧ s.b j (j + 1) = 2 * h0

/-- The nodes, the edges and the darts of a configuration `vv`. -/
def nodes (vv : ℕ → Space) : Set Space := range vv

def edges (vv : ℕ → Space) : Set (Set Space) := range fun i => {vv i, vv (i + 1)}

def darts (vv : ℕ → Space) : Set (Space × Space) := range fun i => (vv i, vv (i + 1))

/-- `BBs_v39 s`. -/
def BBs (s : Scs) : Set (ℕ → Space) :=
  {vv | nodes vv ⊆ ballAnnulus ∧ periodic vv s.k ∧
    (∀ i j, s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j) ∧
    (s.k ≤ 3 ∨ convexLocalFan (nodes vv) (edges vv) (darts vv))}

open Classical in
/-- `dsv_v39 s vv`. -/
noncomputable def dsv (s : Scs) (vv : ℕ → Space) : ℝ :=
  s.d + 0.1 * (if s.IsEar then 1 else -1) *
    ∑ᶠ i ∈ {i | i < s.k ∧ s.J i (i + 1)}, (cstab - dist (vv i) (vv (i + 1)))

/-- `taustar_v39 s vv`. -/
noncomputable def taustar (s : Scs) (vv : ℕ → Space) : ℝ :=
  if s.k ≤ 3 then tau3 (vv 0) (vv 1) (vv 2) - s.dsv vv
  else tauFun (nodes vv) (edges vv) (darts vv) - s.dsv vv

/-- `BBprime_v39 s`. -/
def BBprime (s : Scs) : Set (ℕ → Space) :=
  {vv | vv ∈ s.BBs ∧ (∀ ww ∈ s.BBs, s.taustar vv ≤ s.taustar ww) ∧ s.taustar vv < 0}

/-- `BBindex_v39 s vv`. -/
noncomputable def BBindex (s : Scs) (vv : ℕ → Space) : ℕ :=
  {i | i < s.k ∧ s.a i (i + 1) = dist (vv i) (vv (i + 1))}.ncard

/-- `BBindex_min_v39 s`. -/
noncomputable def BBindexMin (s : Scs) : ℕ := sInf (s.BBindex '' s.BBprime)

/-- `BBprime2_v39 s`. -/
def BBprime2 (s : Scs) : Set (ℕ → Space) :=
  {vv | vv ∈ s.BBprime ∧ s.BBindex vv = s.BBindexMin}

/-- `MMs_v39 s`. -/
def MMs (s : Scs) : Set (ℕ → Space) :=
  {vv | vv ∈ s.BBprime2 ∧
    (∀ i, s.str i → azim 0 (vv i) (vv (i + 1)) (vv (i + (s.k - 1))) = π) ∧
    (∀ i, s.lo i → ‖vv i‖ = 2) ∧ (∀ i, s.hi i → ‖vv i‖ = 2 * h0) ∧
    (∀ i j, s.am i j ≤ dist (vv i) (vv j)) ∧ (∀ i j, dist (vv i) (vv j) ≤ s.bm i j)}

end Scs

/-- `scs_arrow_v39 S1 S2`. -/
def scsArrow (S1 S2 : Set Scs) : Prop :=
  (∀ s ∈ S2, s.IsScs) ∧ ((∀ s ∈ S1, s.MMs = ∅) ∨ ∃ s ∈ S2, s.MMs ≠ ∅)

/-! ### Building systems -/

/-- `mk_unadorned_v39 k d a b`. -/
def mkUnadorned (k : ℕ) (d : ℝ) (a b : ℕ → ℕ → ℝ) : Scs :=
  ⟨k, d, a, a, b, b, fun _ _ => False, fun _ => False, fun _ => False, fun _ => False⟩

/-- `cs_adj k a1 a2`. -/
noncomputable def csAdj (k : ℕ) (a1 a2 : ℝ) (i j : ℕ) : ℝ :=
  if i % k = j % k then 0
  else if j % k = (i + 1) % k ∨ (j + 1) % k = i % k then a1 else a2

/-- `psort k u`. -/
def psort (k : ℕ) (u : ℕ × ℕ) : ℕ × ℕ :=
  if u.1 % k ≤ u.2 % k then (u.1 % k, u.2 % k) else (u.2 % k, u.1 % k)

/-- `ASSOCD_v39 a l d`. -/
def assocD {γ : Type*} (x : ℕ × ℕ) : List ((ℕ × ℕ) × γ) → γ → γ
  | [], d => d
  | h :: t, d => if x = h.1 then h.2 else assocD x t d

/-- `funlist_v39 data d k`. -/
noncomputable def funlist (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k : ℕ) (i j : ℕ) : ℝ :=
  if i % k = j % k then 0
  else assocD (psort k (i, j)) (data.map fun p => (psort k p.1, p.2)) d

/-- `scs_stab_diag_v39 s i j`. -/
noncomputable def scsStabDiag (s : Scs) (i j : ℕ) : Scs :=
  mkUnadorned s.k s.d s.a fun i' j' =>
    if psort s.k (i, j) = psort s.k (i', j') then cstab else s.b i' j'

/-! ### The initial systems -/

local notation "s8" => Flyspeck.sqrt8

noncomputable def scs_6I1 : Scs := mkUnadorned 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6)

noncomputable def scs_5I1 : Scs := mkUnadorned 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6)

noncomputable def scs_4I1 : Scs := mkUnadorned 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6)

noncomputable def scs_3I1 : Scs := mkUnadorned 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6)

noncomputable def scs_5I2 : Scs := mkUnadorned 5 0.616 (csAdj 5 2 s8) (csAdj 5 (2 * h0) 6)

noncomputable def scs_4I2 : Scs := mkUnadorned 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6)

noncomputable def scs_5I3 : Scs := mkUnadorned 5 0.616
  (funlist [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0),
    ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5)
  (funlist [((0, 1), s8), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)]
    (2 * h0) 5)

noncomputable def scs_4I3 : Scs := mkUnadorned 4 0.477
  (funlist [((0, 1), 2 * h0), ((0, 2), s8), ((1, 3), s8)] 2 4)
  (funlist [((0, 1), s8), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- `s_init_list_v39`, as `s_init_list_alt` gives it. -/
noncomputable def sInitList : List Scs :=
  [scs_6I1, scs_5I1, scs_4I1, scs_3I1, scs_5I2, scs_4I2, scs_5I3, scs_4I3]

/-! ### The terminal systems -/

noncomputable def scs_6T1 : Scs := mkUnadorned 6 (dTame 6) (csAdj 6 2 cstab) (csAdj 6 2 6)

noncomputable def scs_5T1 : Scs := mkUnadorned 5 0.616 (csAdj 5 2 cstab) (csAdj 5 2 6)

noncomputable def scs_4T1 : Scs := mkUnadorned 4 0.467 (csAdj 4 2 3) (csAdj 4 2 6)

noncomputable def scs_4T2 : Scs := mkUnadorned 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 3)

noncomputable def scs_4T3 : Scs := mkUnadorned 4 0.513
  (funlist [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
  (funlist [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] 2 4)

noncomputable def scs_4T4 : Scs := mkUnadorned 4 0.477
  (funlist [((0, 1), 2 * h0), ((0, 2), s8), ((1, 3), s8)] 2 4)
  (funlist [((0, 1), s8), ((0, 2), 6), ((1, 3), cstab)] (2 * h0) 4)

noncomputable def scs_4T5 : Scs := mkUnadorned 4 0.513
  (funlist [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
  (funlist [((0, 1), cstab), ((0, 2), 6), ((1, 3), cstab)] (2 * h0) 4)

noncomputable def scs_3T1 : Scs := mkUnadorned 3 0.11
  (funlist [((0, 1), s8)] 2 3) (funlist [((0, 1), cstab)] (2 * h0) 3)

noncomputable def scs_3T2 : Scs := mkUnadorned 3 0 (funlist [] 2 3) (funlist [] 2 3)

noncomputable def scs_3T3 : Scs := mkUnadorned 3 0.476 (funlist [] (2 * h0) 3) (funlist [] cstab 3)

noncomputable def scs_3T4 : Scs := mkUnadorned 3 0.2759
  (funlist [((0, 1), 2)] (2 * h0) 3) (funlist [((0, 1), 2 * h0)] cstab 3)

noncomputable def scs_3T5 : Scs := mkUnadorned 3 0.103
  (funlist [((0, 1), 2 * h0)] 2 3) (funlist [((0, 1), s8)] (2 * h0) 3)

/-- `scs_3T6'`. -/
noncomputable def scs_3T6 : Scs := mkUnadorned 3 0.4348
  (funlist [((0, 1), s8), ((1, 2), s8)] 2 3)
  (funlist [((0, 1), cstab), ((1, 2), cstab)] (2 * h0) 3)

noncomputable def scs_3T7 : Scs := mkUnadorned 3 0.2565
  (funlist [((0, 1), cstab), ((0, 2), cstab), ((1, 2), 2)] 2 3)
  (funlist [((0, 1), 3.62), ((0, 2), cstab), ((1, 2), 2)] 2 3)

/-! ### The intermediate systems -/

noncomputable def scs_5M1 : Scs := mkUnadorned 5 0.616
  (funlist [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0),
    ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5)
  (funlist [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)]
    (2 * h0) 5)

noncomputable def scs_5M2 : Scs := mkUnadorned 5 0.616
  (funlist [((0, 1), 2), ((0, 2), cstab), ((0, 3), cstab), ((1, 3), cstab), ((1, 4), cstab),
    ((2, 4), cstab)] 2 5)
  (funlist [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)]
    (2 * h0) 5)

noncomputable def scs_4M2 : Scs := mkUnadorned 4 0.3789
  (funlist [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4)
  (funlist [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- `scs_4M3'`. -/
noncomputable def scs_4M3 : Scs := mkUnadorned 4 0.513
  (funlist [((0, 1), s8), ((0, 2), s8), ((1, 3), s8)] 2 4)
  (funlist [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- `scs_4M4'`. -/
noncomputable def scs_4M4 : Scs := mkUnadorned 4 0.513
  (funlist [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4)
  (funlist [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- `scs_4M5'`. -/
noncomputable def scs_4M5 : Scs := mkUnadorned 4 0.513
  (funlist [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4)
  (funlist [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- `scs_4M6'`. -/
noncomputable def scs_4M6 : Scs := mkUnadorned 4 0.513
  (funlist [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
  (funlist [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

noncomputable def scs_4M7 : Scs := mkUnadorned 4 0.513
  (funlist [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
  (funlist [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)] (2 * h0) 4)

noncomputable def scs_4M8 : Scs := mkUnadorned 4 0.513
  (funlist [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
  (funlist [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)] (2 * h0) 4)

noncomputable def scs_3M1 : Scs := mkUnadorned 3 0.103
  (funlist [((0, 1), 2 * h0)] 2 3) (funlist [((0, 1), cstab)] (2 * h0) 3)

end Kepler.Sample
