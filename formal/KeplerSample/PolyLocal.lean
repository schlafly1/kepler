/-
Sample port: the fan of a sequence with the closed conditions `PolyCond` is a local fan (the
second part of `CLOSED_SY`, `local/WJSCPRO.hl`).

`polyCond_localFan : 3 < k → PolyCond k vv →
  localFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv)`.

The darts of the hypermap of the fan are `fwd vv i = (vv i, vv (i+1))` and
`bwd vv i = (vv (i+1), vv i)`.  Each node has two neighbours, so the maps are explicit:

* edge map: `fwd i ↦ bwd i ↦ fwd i`;
* node map: `fwd i ↦ bwd (i+(k-1))`, `bwd i ↦ fwd (i+1)`;
* face map: `fwd i ↦ fwd (i+1)`, `bwd i ↦ bwd (i+(k-1))`.

So the `fwd i` are one face, the `bwd i` the other, and the hypermap is dihedral (`dih2k`).

Not Flyspeck's proof.
-/
import KeplerSample.PolyFan

namespace Kepler.Sample
open Set Function Real

/-- The darts along the sequence. -/
def fwd (vv : ℕ → Space) (i : ℕ) : Space × Space := (vv i, vv (i + 1))

/-- The darts against the sequence. -/
def bwd (vv : ℕ → Space) (i : ℕ) : Space × Space := (vv (i + 1), vv i)

/-- `azim_cycle` on a set of two points exchanges them. -/
theorem azimCycle_pair {W : Set Space} {x v p q : Space} (hW : CyclicAt x v W)
    (hE : W = {p, q}) (hpq : p ≠ q) : azimCycle W x v p = q := by
  have hmem : p ∈ W := by rw [hE]; exact mem_insert _ _
  have hns : ¬ W ⊆ {p} := by
    intro h
    have : q ∈ W := by rw [hE]; exact mem_insert_of_mem _ rfl
    exact hpq (h this).symm
  obtain ⟨s1, s2, -⟩ := azimCycle_spec hW hmem hns
  rcases hE.subset s2 with h | h
  · exact absurd h s1
  · exact h

section poly
variable {vv : ℕ → Space} {k : ℕ}

local notation "VV" => Scs.nodes vv
local notation "EV" => Scs.edges vv

theorem poly_inj (hP : PolyCond k vv) : ∀ i j, vv i = vv j → i % k = j % k := by
  intro i j e
  by_contra hne
  have := hP.2.2.1 i j hne
  rw [e, dist_self] at this
  linarith

theorem fwd_mod (hP : PolyCond k vv) {i j : ℕ} (h : i % k = j % k) : fwd vv i = fwd vv j := by
  unfold fwd
  rw [seq_same hP.1 h,
    seq_same hP.1 (show (i + 1) % k = (j + 1) % k from Nat.ModEq.add_right 1 h)]

theorem bwd_mod (hP : PolyCond k vv) {i j : ℕ} (h : i % k = j % k) : bwd vv i = bwd vv j := by
  unfold bwd
  rw [seq_same hP.1 h,
    seq_same hP.1 (show (i + 1) % k = (j + 1) % k from Nat.ModEq.add_right 1 h)]

theorem poly_mem_darts (hk : 3 < k) (hP : PolyCond k vv) (y : Space × Space) :
    y ∈ dartsOfHyp EV VV ↔ ∃ i, y = fwd vv i ∨ y = bwd vv i := by
  constructor
  · rintro (ho | ⟨-, h2, h3⟩)
    · obtain ⟨m, hm⟩ := ho
      have hm' : ({vv m, vv (m + 1)} : Set Space) = {y.1, y.2} := hm
      rcases pair_eq_pair_iff.1 hm' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨m, Or.inl (Prod.ext e1.symm e2.symm)⟩
      · exact ⟨m, Or.inr (Prod.ext e2.symm e1.symm)⟩
    · obtain ⟨i, hi⟩ := h2
      have h3' : EE y.1 EV = ∅ := h3
      rw [← hi, EE_eq (by omega) hP.1 (poly_inj hP) i] at h3'
      exact absurd h3' (insert_nonempty _ _).ne_empty
  · rintro ⟨i, rfl | rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨i, pair_comm _ _⟩

theorem fwd_mem (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) : fwd vv i ∈ dartsOfHyp EV VV :=
  (poly_mem_darts hk hP _).2 ⟨i, Or.inl rfl⟩

theorem bwd_mem (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) : bwd vv i ∈ dartsOfHyp EV VV :=
  (poly_mem_darts hk hP _).2 ⟨i, Or.inr rfl⟩

/-! ### The three maps -/

theorem ee_fwd (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) :
    eeOfHyp 0 VV EV (fwd vv i) = bwd vv i := by
  unfold eeOfHyp
  rw [if_pos (fwd_mem hk hP i)]
  rfl

theorem ee_bwd (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) :
    eeOfHyp 0 VV EV (bwd vv i) = fwd vv i := by
  unfold eeOfHyp
  rw [if_pos (bwd_mem hk hP i)]
  rfl

theorem azimCycle_prev (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) :
    azimCycle (EE (vv i) EV) 0 (vv i) (vv (i + (k - 1))) = vv (i + 1) := by
  have hE := EE_eq (by omega) hP.1 (poly_inj hP) i
  rw [pair_comm] at hE
  exact azimCycle_pair (fan_cyclicAt (polyCond_fan hk hP) (vv i)) hE
    (next_ne (by omega) (poly_inj hP) i).symm

theorem nn_fwd (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) :
    nnOfHyp 0 VV EV (fwd vv i) = bwd vv (i + (k - 1)) := by
  unfold nnOfHyp
  rw [if_pos (fwd_mem hk hP i)]
  show (vv i, azimCycle (EE (vv i) EV) 0 (vv i) (vv (i + 1))) =
    (vv (i + (k - 1) + 1), vv (i + (k - 1)))
  rw [azimCycle_seq (by omega) hP.1 (poly_inj hP) (polyCond_fan hk hP) i,
    show i + (k - 1) + 1 = i + k by omega, hP.1 i]

theorem nn_bwd (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) :
    nnOfHyp 0 VV EV (bwd vv i) = fwd vv (i + 1) := by
  unfold nnOfHyp
  rw [if_pos (bwd_mem hk hP i)]
  have e : vv (i + 1 + (k - 1)) = vv i := by
    rw [show i + 1 + (k - 1) = i + k by omega]
    exact hP.1 i
  show (vv (i + 1), azimCycle (EE (vv (i + 1)) EV) 0 (vv (i + 1)) (vv i)) =
    (vv (i + 1), vv (i + 1 + 1))
  have := azimCycle_prev hk hP (i + 1)
  rw [e] at this
  rw [this]

theorem ff_fwd (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) :
    ffOfHyp 0 VV EV (fwd vv i) = fwd vv (i + 1) := by
  have h := ff_ee_nn (polyCond_fan hk hP) (fwd vv (i + 1))
  rw [nn_fwd hk hP, bwd_mod hP (show (i + 1 + (k - 1)) % k = i % k by
    rw [show i + 1 + (k - 1) = i + k by omega, Nat.add_mod_right]), ee_bwd hk hP] at h
  exact h

theorem ff_bwd (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) :
    ffOfHyp 0 VV EV (bwd vv i) = bwd vv (i + (k - 1)) := by
  have h := ff_ee_nn (polyCond_fan hk hP) (bwd vv (i + (k - 1)))
  rw [nn_bwd hk hP, fwd_mod hP (show (i + (k - 1) + 1) % k = i % k by
    rw [show i + (k - 1) + 1 = i + k by omega, Nat.add_mod_right]), ee_fwd hk hP] at h
  exact h

theorem iter_fwd (hk : 3 < k) (hP : PolyCond k vv) (i n : ℕ) :
    (ffOfHyp 0 VV EV)^[n] (fwd vv i) = fwd vv (i + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, ff_fwd hk hP, add_assoc]

theorem iter_bwd (hk : 3 < k) (hP : PolyCond k vv) (n : ℕ) :
    ∀ j, (ffOfHyp 0 VV EV)^[n] (bwd vv (j + n)) = bwd vv j := by
  induction n with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    rw [iterate_succ_apply, ff_bwd hk hP, bwd_mod hP (show (j + (n + 1) + (k - 1)) % k =
      (j + n) % k by rw [show j + (n + 1) + (k - 1) = j + n + k by omega, Nat.add_mod_right])]
    exact ih j

/-! ### The two faces -/

theorem orbit_fwd (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) :
    orbitMap (ffOfHyp 0 VV EV) (fwd vv i) = range (fwd vv) := by
  ext y
  constructor
  · rintro ⟨n, -, rfl⟩
    exact ⟨i + n, (iter_fwd hk hP i n).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j + i * (k - 1), Nat.zero_le _, ?_⟩
    rw [iter_fwd hk hP]
    apply fwd_mod hP
    have : i + (j + i * (k - 1)) = j + i * k := by
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    rw [this, Nat.add_mul_mod_self_right]

theorem orbit_bwd (hk : 3 < k) (hP : PolyCond k vv) (i : ℕ) :
    orbitMap (ffOfHyp 0 VV EV) (bwd vv i) = range (bwd vv) := by
  have hstep : ∀ n j, (ffOfHyp 0 VV EV)^[n] (bwd vv j) ∈ range (bwd vv) := by
    intro n
    induction n with
    | zero => intro j; exact ⟨j, rfl⟩
    | succ n ih =>
      intro j
      rw [iterate_succ_apply, ff_bwd hk hP]
      exact ih _
  ext y
  constructor
  · rintro ⟨n, -, rfl⟩
    exact hstep n i
  · rintro ⟨j, rfl⟩
    refine ⟨i + j * (k - 1), Nat.zero_le _, ?_⟩
    have e : bwd vv i = bwd vv (j + (i + j * (k - 1))) := by
      apply bwd_mod hP
      have : j + (i + j * (k - 1)) = i + j * k := by
        obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      rw [this, Nat.add_mul_mod_self_right]
    rw [e, iter_bwd hk hP]

theorem fwd_ne_bwd (hk : 3 < k) (hP : PolyCond k vv) (i j : ℕ) : fwd vv i ≠ bwd vv j := by
  intro e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have h1 : i % k = (j + 1) % k := poly_inj hP _ _ e1
  have h2 : (i + 1) % k = j % k := poly_inj hP _ _ e2
  have h3 : (i + 1 + 1) % k = (j + 1) % k := Nat.ModEq.add_right 1 h2
  rw [← h1] at h3
  exact mod_shift_ne (i := i) (c := 2) (by norm_num) (by omega) h3.symm

theorem fwd_card (hk : 3 < k) (hP : PolyCond k vv) : (range (fwd vv)).ncard = k := by
  have e : range (fwd vv) = fwd vv '' (Finset.range k : Set ℕ) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i % k, by simpa using Nat.mod_lt i (by omega), fwd_mod hP (Nat.mod_mod _ _)⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩
  have inj : InjOn (fwd vv) (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < k := by simpa using hi
    have hj' : j < k := by simpa using hj
    have := poly_inj hP i j (Prod.mk.inj hij).1
    rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this
  rw [e, inj.ncard_image, ncard_coe_finset, Finset.card_range]

theorem bwd_card (hk : 3 < k) (hP : PolyCond k vv) : (range (bwd vv)).ncard = k := by
  have e : range (bwd vv) = bwd vv '' (Finset.range k : Set ℕ) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i % k, by simpa using Nat.mod_lt i (by omega), bwd_mod hP (Nat.mod_mod _ _)⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩
  have inj : InjOn (bwd vv) (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < k := by simpa using hi
    have hj' : j < k := by simpa using hj
    have := poly_inj hP i j (Prod.mk.inj hij).2
    rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this
  rw [e, inj.ncard_image, ncard_coe_finset, Finset.card_range]

theorem darts_union (hk : 3 < k) (hP : PolyCond k vv) :
    dartsOfHyp EV VV = range (fwd vv) ∪ range (bwd vv) := by
  ext y
  rw [poly_mem_darts hk hP]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩

theorem nn_image_fwd (hk : 3 < k) (hP : PolyCond k vv) :
    nnOfHyp 0 VV EV '' range (fwd vv) = range (bwd vv) := by
  ext y
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, (nn_fwd hk hP i).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨fwd vv (j + 1), ⟨_, rfl⟩, ?_⟩
    rw [nn_fwd hk hP]
    exact bwd_mod hP (by rw [show j + 1 + (k - 1) = j + k by omega, Nat.add_mod_right])

theorem nn_image_bwd (hk : 3 < k) (hP : PolyCond k vv) :
    nnOfHyp 0 VV EV '' range (bwd vv) = range (fwd vv) := by
  ext y
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, (nn_bwd hk hP i).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨bwd vv (j + (k - 1)), ⟨_, rfl⟩, ?_⟩
    rw [nn_bwd hk hP]
    exact fwd_mod hP (by rw [show j + (k - 1) + 1 = j + k by omega, Nat.add_mod_right])

/-! ### The local fan -/

/-- The fan of a sequence with the closed conditions is a local fan. -/
theorem polyCond_localFan (hk : 3 < k) (hP : PolyCond k vv) :
    localFan VV EV (Scs.darts vv) := by
  have hfan := polyCond_fan hk hP
  obtain ⟨eD, eE, eN, eF⟩ := ELMS_OF_HYPERMAP_HYP hfan
  have hdarts : Scs.darts vv = range (fwd vv) := rfl
  have hfix : ∀ y, y ∉ dartsOfHyp EV VV →
      ffOfHyp 0 VV EV y = y ∧ nnOfHyp 0 VV EV y = y := by
    intro y hy
    unfold ffOfHyp nnOfHyp
    rw [if_neg hy, if_neg hy]
    exact ⟨rfl, rfl⟩
  refine ⟨hfan, ⟨fwd vv 0, ?_, ?_⟩, ?_⟩
  · rw [eD]
    exact fwd_mem hk hP 0
  · unfold Hypermap.face
    rw [eF, orbit_fwd hk hP]
    rfl
  · rw [hdarts, fwd_card hk hP]
    simp only [dih2k, Hypermap.face, eD, eE, eN, eF]
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have f1 : (range (fwd vv)).Finite :=
        finite_of_ncard_ne_zero (by rw [fwd_card hk hP]; omega)
      have f2 : (range (bwd vv)).Finite :=
        finite_of_ncard_ne_zero (by rw [bwd_card hk hP]; omega)
      have hdis : Disjoint (range (fwd vv)) (range (bwd vv)) := by
        rw [disjoint_left]
        rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
        exact fwd_ne_bwd hk hP i j hj.symm
      rw [darts_union hk hP, ncard_union_eq hdis f1 f2, fwd_card hk hP, bwd_card hk hP]
      ring
    · intro x hx
      obtain ⟨i, rfl | rfl⟩ := (poly_mem_darts hk hP x).1 hx
      · rw [orbit_fwd hk hP, nn_image_fwd hk hP]
        exact darts_union hk hP
      · rw [orbit_bwd hk hP, nn_image_bwd hk hP, union_comm]
        exact darts_union hk hP
    · intro i h0 hi e
      have h1 := congrFun e (fwd vv 0)
      rw [iter_fwd hk hP, id_eq] at h1
      have h2 := poly_inj hP _ _ (Prod.mk.inj h1).1
      rw [zero_add, Nat.mod_eq_of_lt hi, Nat.zero_mod] at h2
      omega
    · funext y
      rw [id_eq]
      by_cases hy : y ∈ dartsOfHyp EV VV
      · obtain ⟨i, rfl | rfl⟩ := (poly_mem_darts hk hP y).1 hy
        · rw [iter_fwd hk hP]
          exact fwd_mod hP (Nat.add_mod_right _ _)
        · have e : bwd vv i = bwd vv (i + k) := bwd_mod hP (Nat.add_mod_right _ _).symm
          rw [e, iter_bwd hk hP]
          exact e
      · exact iterate_fixed (hfix y hy).1 k
    · intro i h0 hi e
      obtain rfl : i = 1 := by omega
      have h1 := congrFun e (fwd vv 0)
      rw [iterate_one, id_eq, ee_fwd hk hP] at h1
      exact fwd_ne_bwd hk hP 0 0 h1.symm
    · funext y
      rw [id_eq]
      exact ee_ee y
    · intro i h0 hi e
      obtain rfl : i = 1 := by omega
      have h1 := congrFun e (fwd vv 0)
      rw [iterate_one, id_eq, nn_fwd hk hP] at h1
      exact fwd_ne_bwd hk hP 0 _ h1.symm
    · funext y
      rw [id_eq]
      show nnOfHyp 0 VV EV (nnOfHyp 0 VV EV y) = y
      by_cases hy : y ∈ dartsOfHyp EV VV
      · obtain ⟨i, rfl | rfl⟩ := (poly_mem_darts hk hP y).1 hy
        · rw [nn_fwd hk hP, nn_bwd hk hP]
          exact fwd_mod hP (by rw [show i + (k - 1) + 1 = i + k by omega, Nat.add_mod_right])
        · rw [nn_bwd hk hP, nn_fwd hk hP]
          exact bwd_mod hP (by rw [show i + 1 + (k - 1) = i + k by omega, Nat.add_mod_right])
      · rw [(hfix y hy).2, (hfix y hy).2]

end poly

end Kepler.Sample
