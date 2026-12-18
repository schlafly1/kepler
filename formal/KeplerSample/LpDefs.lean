/-
Sample port, stage 1 of `linear_programming_results`: the definitions of the linear programs
(`formal_lp/hypermap/ineqs/lp_ineqs_defs.hl`, and the beginning of
`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`).

* `Hypermap.HypIso`: `hyp_iso`, an isomorphism of hypermaps given by a map;
* the variables of the linear programs as functions of a dart, a node or a face of a fan:
  `azim2Fan`, `azim3Fan`, `ynFan`, `lnFan`, `rhoFan`, `yeFan`, `y1Fan`, ..., `y9Fan`,
  `y4'Fan`, `rhazimFan`, `rhazim2Fan`, `rhazim3Fan`, `solFan`, `tauFan`;
* `lpFan` (`lp_fan`), `lpCond` (`lp_cond`), `lpTau` (`lp_tau`), `addDiag` (`add_diag`);
* `contravening_lp_fan`;
* `lnsum_ineq`, `lnsum13_ineq`, `lnsum13_high_strict`, `lnsum13_mid`: the inequalities on the
  norms of the nodes of a contravening packing.
-/
import KeplerSample.Chain

namespace Kepler.Sample
open Set Function Real

/-- `hyp_iso f (H,K)`. -/
def Hypermap.HypIso {α β : Type*} (f : α → β) (H : Hypermap α) (K : Hypermap β) : Prop :=
  BijOn f H.dart K.dart ∧ ∀ x ∈ H.dart, K.edgeMap (f x) = f (H.edgeMap x) ∧
    K.nodeMap (f x) = f (H.nodeMap x) ∧ K.faceMap (f x) = f (H.faceMap x)

theorem Hypermap.iso_iff_hypIso {α β : Type*} (H : Hypermap α) (K : Hypermap β) :
    H.Iso K ↔ ∃ f, Hypermap.HypIso f H K := Iff.rfl

/-! ### The variables of the linear programs -/

/-- `f_fan_pair_ext (V,E)`, as the face map of the hypermap of the fan. -/
noncomputable def fFan (V : Set Space) (E : Set (Set Space)) : Space × Space → Space × Space :=
  (hypermapOfFan V E).faceMap

/-- `inverse (f_fan_pair_ext (V,E))`. -/
noncomputable def fInvFan (V : Set Space) (E : Set (Set Space)) :
    Space × Space → Space × Space :=
  inverseFn (fFan V E)

/-- `azim2_fan`. -/
noncomputable def azim2Fan (V : Set Space) (E : Set (Set Space)) (x : Space × Space) : ℝ :=
  azimDart V E (fFan V E x)

/-- `azim3_fan`. -/
noncomputable def azim3Fan (V : Set Space) (E : Set (Set Space)) (x : Space × Space) : ℝ :=
  azimDart V E (fInvFan V E x)

/-- `yn_fan`. -/
noncomputable def ynFan (v : Space) : ℝ := ‖v‖

/-- `ln_fan`. -/
noncomputable def lnFan (v : Space) : ℝ := lmfun (ynFan v / 2)

/-- `rho_fan`. -/
noncomputable def rhoFan (v : Space) : ℝ := |1 + sol0 / π * (1 - lnFan v)|

/-- `ye_fan`. -/
noncomputable def yeFan (x : Space × Space) : ℝ := dist x.1 x.2

/-- `y1_fan`. -/
noncomputable def y1Fan (x : Space × Space) : ℝ := ‖x.1‖

/-- `y2_fan`. -/
noncomputable def y2Fan (x : Space × Space) : ℝ := ‖x.2‖

/-- `y3_fan`. -/
noncomputable def y3Fan (V : Set Space) (E : Set (Set Space)) (x : Space × Space) : ℝ :=
  ‖(fInvFan V E x).1‖

/-- `y4_fan`. -/
noncomputable def y4Fan (V : Set Space) (E : Set (Set Space)) (x : Space × Space) : ℝ :=
  yeFan (fFan V E x)

/-- `y5_fan`. -/
noncomputable def y5Fan (V : Set Space) (E : Set (Set Space)) (x : Space × Space) : ℝ :=
  yeFan (fInvFan V E x)

/-- `y6_fan`. -/
noncomputable def y6Fan (x : Space × Space) : ℝ := yeFan x

/-- `y8_fan`. -/
noncomputable def y8Fan (V : Set Space) (E : Set (Set Space)) (x : Space × Space) : ℝ :=
  y5Fan V E (fInvFan V E x)

/-- `y9_fan`. -/
noncomputable def y9Fan (V : Set Space) (E : Set (Set Space)) (x : Space × Space) : ℝ :=
  yeFan (fFan V E x)

/-- `rhazim_fan`. -/
noncomputable def rhazimFan (V : Set Space) (E : Set (Set Space)) (x : Space × Space) : ℝ :=
  |1 + sol0 / π * (1 - lmfun (hDart x))| * azimDart V E x

/-- `rhazim2_fan`. -/
noncomputable def rhazim2Fan (V : Set Space) (E : Set (Set Space)) (x : Space × Space) : ℝ :=
  rhazimFan V E (fFan V E x)

/-- `rhazim3_fan`. -/
noncomputable def rhazim3Fan (V : Set Space) (E : Set (Set Space)) (x : Space × Space) : ℝ :=
  rhazimFan V E (fInvFan V E x)

/-- `sol_fan`. -/
noncomputable def solFan (V : Set Space) (E : Set (Set Space)) (f : Set (Space × Space)) : ℝ :=
  |(∑ᶠ x ∈ f, (azimDart V E x - π)) + 2 * π|

/-- `tau_fan`. -/
noncomputable def tauFan (V : Set Space) (E : Set (Set Space)) (f : Set (Space × Space)) : ℝ :=
  |tauVEF V E f|

/-- `y4'_fan`, a diagonal. -/
noncomputable def y4'Fan (V : Set Space) (E : Set (Set Space)) (x : Space × Space) : ℝ :=
  dist x.2 (fInvFan V E x).1

/-- `y7_fan`. -/
noncomputable def y7Fan (V : Set Space) (E : Set (Set Space)) (x : Space × Space) : ℝ :=
  ‖(fInvFan V E (fInvFan V E x)).1‖

/-- `yn_list h`. -/
noncomputable def ynList (h : ℕ → Space) (i : ℕ) : ℝ := ynFan (h i)

/-- `ln_list h`. -/
noncomputable def lnList (h : ℕ → Space) (i : ℕ) : ℝ := lnFan (h i)

/-! ### The conditions -/

/-- `lp_fan (V,E)`. -/
def lpFan (V : Set Space) (E : Set (Set Space)) : Prop :=
  FAN 0 V E ∧ fullySurrounded V E ∧
    (∀ v w, v ∈ V → w ∈ V → v ≠ w → {v, w} ∉ E → 2.52 ≤ dist v w) ∧
    V ⊆ ballAnnulus ∧ Packing V

/-- `lp_cond (L,g,h) (V,E)`. -/
def lpCond (L : List (List ℕ)) (g : ℕ × ℕ → Space × Space) (h : ℕ → Space) (V : Set Space)
    (E : Set (Set Space)) : Prop :=
  lpFan V E ∧ GoodList L ∧ GoodListNodes L ∧
    Hypermap.HypIso g (hypermapOfList L) (hypermapOfFan V E) ∧
    BijOn h (elementsOfList L) V ∧ (∀ d, g d = (h d.1, h d.2)) ∧
    ∀ x, x ∈ elementsOfList L ↔ h x ∈ V

/-- `lp_tau (V,E)`. -/
def lpTau (V : Set Space) (E : Set (Set Space)) : Prop :=
  ∀ f ∈ (hypermapOfFan V E).faceSet, 0 ≤ tauVEF V E f

open Classical in
/-- `add_diag (V,E) (v,w)`. -/
noncomputable def addDiag (V : Set Space) (E : Set (Set Space)) (p : Space × Space) :
    Set (Set Space) :=
  if p ∈ dart1OfFan E then insert {p.2, sigmaFan 0 V E p.1 p.2} E else E

/-! ### A contravening packing -/

variable {V : Set Space}

/-- `contravening_lp_fan`. -/
theorem contravening_lp_fan (cV : contravening V) : lpFan V (ESTD V) := by
  refine ⟨CONTRAVENING_FAN cV, CONTRAVENING_IMP_FULLY_SURROUNDED cV, ?_, cV.2.1, cV.1⟩
  intro v w hv hw hne hE
  by_contra hlt
  rw [not_le] at hlt
  refine hE ⟨v, w, hv, hw, hne, ?_, rfl⟩
  unfold h0
  linarith

theorem sum_affine (l : List ℕ) (f : ℕ → ℝ) :
    (l.map fun y => (252 / 100 - f y) / (52 / 100)).sum =
      (252 / 100 * l.length - (l.map f).sum) / (52 / 100) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

theorem sum_shift (l : List ℕ) (f : ℕ → ℝ) :
    (l.map fun y => f y - 2).sum = (l.map f).sum - 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

variable {L : List (List ℕ)} {h : ℕ → Space}

theorem nodup_elements (L : List (List ℕ)) : (listOfElements L).Nodup := by
  unfold listOfElements
  exact @List.nodup_dedup ℕ (Classical.decEq ℕ) _

/-- `lnsum_ineq`. -/
theorem lnsum_ineq (cV : contravening V) (bij : BijOn h (elementsOfList L) V) :
    12 ≤ ((listOfElements L).map (lnList h)).sum := by
  have e1 : elementsOfList L = ↑(listOfElements L).toFinset := by
    ext x
    simp [elementsOfList]
  have e2 : scriptL V = ((listOfElements L).map (lnList h)).sum := by
    unfold scriptL
    rw [← bij.image_eq, finsum_mem_image bij.injOn, e1, finsum_mem_coe_finset,
      List.sum_toFinset _ (nodup_elements L)]
    rfl
  rw [← e2]
  exact le_of_lt cV.2.2.1

theorem yn_bounds (cV : contravening V) (bij : BijOn h (elementsOfList L) V) {y : ℕ}
    (hy : y ∈ listOfElements L) : 2 ≤ ynList h y ∧ ynList h y ≤ 252 / 100 := by
  have h1 := annulus_bounds cV.2.1 (bij.mapsTo (show y ∈ elementsOfList L from hy))
  rw [dist_zero_right] at h1
  unfold ynList ynFan
  constructor
  · exact h1.1
  · have := h1.2
    norm_num at this ⊢
    exact this

/-- `lnsum13_ineq`. -/
theorem lnsum13_ineq (cV : contravening V) (bij : BijOn h (elementsOfList L) V)
    (h13 : (listOfElements L).length = 13) :
    ((listOfElements L).map fun y => ynList h y - 2).sum ≤ 52 / 100 := by
  have e : (listOfElements L).map (lnList h) =
      (listOfElements L).map fun y => (252 / 100 - ynList h y) / (52 / 100) := by
    refine List.map_congr_left fun y hy => ?_
    exact lmfun_annulus (yn_bounds cV bij hy).2
  have h1 := lnsum_ineq cV bij
  rw [e, sum_affine, h13] at h1
  rw [sum_shift, h13]
  rw [le_div_iff₀ (by norm_num)] at h1
  push_cast at h1 ⊢
  linarith

theorem sum_pair_le {l : List ℕ} (hl : l.Nodup) {g : ℕ → ℝ} (hg : ∀ y ∈ l, 0 ≤ g y) {i j : ℕ}
    (hi : i ∈ l) (hj : j ∈ l) (hij : i ≠ j) : g i + g j ≤ (l.map g).sum := by
  rw [← List.sum_toFinset _ hl, ← Finset.sum_pair hij]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact List.mem_toFinset.2 hi
    · exact List.mem_toFinset.2 hj
  · intro x hx _
    exact hg x (List.mem_toFinset.1 hx)

/-- `lnsum13_high_strict`. -/
theorem lnsum13_high_strict (cV : contravening V) (bij : BijOn h (elementsOfList L) V)
    (h13 : (listOfElements L).length = 13) {i : ℕ} (hi : i ∈ listOfElements L)
    (h236 : 236 / 100 ≤ ynList h i) {j : ℕ} (hj : j ∈ listOfElements L) (hji : j ≠ i) :
    ynList h j < 218 / 100 := by
  have h1 := lnsum13_ineq cV bij h13
  have h2 := sum_pair_le (nodup_elements L) (g := fun y => ynList h y - 2)
    (fun y hy => by have := (yn_bounds cV bij hy).1; linarith) hi hj (Ne.symm hji)
  linarith

/-- `lnsum13_mid`. -/
theorem lnsum13_mid (cV : contravening V) (bij : BijOn h (elementsOfList L) V)
    (h13 : (listOfElements L).length = 13) {i j : ℕ} (hi : i ∈ listOfElements L)
    (hj : j ∈ listOfElements L) (hij : i ≠ j) (h1 : 218 / 100 ≤ ynList h i)
    (h2 : 218 / 100 ≤ ynList h j) :
    (∀ k ∈ listOfElements L, k ≠ i → k ≠ j → ynList h k ≤ 218 / 100) ∧
      ynList h i ≤ 236 / 100 ∧ ynList h j ≤ 236 / 100 := by
  have hs := lnsum13_ineq cV bij h13
  have hg : ∀ y ∈ listOfElements L, 0 ≤ (fun y => ynList h y - 2) y := fun y hy => by
    have := (yn_bounds cV bij hy).1
    show 0 ≤ ynList h y - 2
    linarith
  have hp : (ynList h i - 2) + (ynList h j - 2) ≤
      ((listOfElements L).map fun y => ynList h y - 2).sum :=
    sum_pair_le (nodup_elements L) hg hi hj hij
  refine ⟨?_, by linarith, by linarith⟩
  intro k hk hki hkj
  by_contra hc
  rw [not_le] at hc
  have key : (ynList h k - 2) + (ynList h i - 2) + (ynList h j - 2) ≤
      ((listOfElements L).map fun y => ynList h y - 2).sum := by
    rw [← List.sum_toFinset _ (nodup_elements L)]
    have hsub : ({k, i, j} : Finset ℕ) ⊆ (listOfElements L).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact List.mem_toFinset.2 hk
      · exact List.mem_toFinset.2 hi
      · exact List.mem_toFinset.2 hj
    have h4 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => ynList h y - 2) hsub
      (fun x hx _ => hg x (List.mem_toFinset.1 hx))
    rw [Finset.sum_insert (by simp [hki, hkj]), Finset.sum_pair hij] at h4
    linarith
  linarith

end Kepler.Sample
