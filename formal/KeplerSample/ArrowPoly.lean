/-
Sample port: polygons of the reductions of the stable constraint systems (for `LKGRQUI`,
`YXIONXL3`, `SCS_OPP`, ...; `local/LKGRQUI.hl`, `local/YXIONXL.hl`, `local/YXIONXL2.hl`).

A configuration of a system with `3 < k` is a sequence with the closed conditions `PolyCond`.

* `tauS k vv`: the sum of `tau`; `tauK_poly`: it is `tauK` for a sequence with `PolyCond`.
* `Cyc k vv`: the triple product of three nodes in cyclic order is not negative;
  `cyc_of_poly`: this holds for `k ≤ 5`, as two of the three nodes are then on an edge.
* `sub_poly`: the nodes `vv (f i)` of a sequence with `PolyCond` and `Cyc`, for `f` increasing
  with `f (i + m) = f i + k`, are a sequence with `PolyCond`, if consecutive ones are at most
  `3.01` apart.  This gives the two polygons on a diagonal and the rotations (`shift_poly`).
* `refl_poly`: the reflected sequence `-vv (c + (k - i % k))`.
* `tauS_shift`: `tauS` of a rotated sequence.
* `mem_BBs_poly`, `mem_BBs_tri`, `poly_of_BBs`: configurations and `PolyCond`.
-/
import KeplerSample.ArrowSys

namespace Kepler.Sample
open Set Function Real

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

theorem triple_neg3 (a b c : Space) : triple (-a) (-b) (-c) = -triple a b c := by tr

theorem triple_swap12 (a b c : Space) : triple b a c = -triple a b c := by tr

theorem triple_self_13 (a b : Space) : triple a b a = 0 := by tr

theorem triple_self_23 (a b : Space) : triple a b b = 0 := by tr

theorem dihV_neg (a b c : Space) : dihV 0 (-a) (-b) (-c) = dihV 0 a b c := by
  have h : ∀ x : Space, projA (-a) (-x) = -projA a x := by
    intro x
    unfold projA
    simp only [inner_neg_neg, smul_neg]
    abel
  rw [dihV_proj, dihV_proj, h, h, inner_neg_neg, norm_neg, norm_neg]

theorem tau3_rot (a b c : Space) : tau3 a b c = tau3 b c a := by
  unfold tau3
  ring

theorem tau3_swap (a b c : Space) : tau3 a b c = tau3 a c b := by
  unfold tau3
  rw [dihV_swap a b c, dihV_swap b c a, dihV_swap c a b]
  ring

theorem modeq_window {k x y : ℕ} (h : x % k = y % k) (h1 : x ≤ y) (h2 : y < x + k) : x = y := by
  have hd : k ∣ y - x := (Nat.modEq_iff_dvd' h1).1 h
  have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega

theorem sum_range_shift {F : ℕ → ℝ} {k : ℕ} (hF : periodic F k) (c : ℕ) :
    ∑ i ∈ Finset.range k, F (i + c) = ∑ i ∈ Finset.range k, F i := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun i => F (i + c)) k
    have h2 := Finset.sum_range_succ' (fun i => F (i + c)) k
    have e : F (k + c) = F (0 + c) := by
      rw [zero_add, add_comm]
      exact hF c
    have e2 : ∀ i, F (i + (c + 1)) = F (i + 1 + c) := fun i => by
      congr 1
      omega
    simp only [e2]
    linarith

section poly
variable {vv : ℕ → Space} {k : ℕ}

/-- The sum of `tau` of a sequence of period `k`. -/
noncomputable def tauS (k : ℕ) (vv : ℕ → Space) : ℝ :=
  ∑ i ∈ Finset.range k, rhoFun ‖vv i‖ * dihV 0 (vv i) (vv (i + 1)) (vv (i + (k - 1))) -
    (π + sol0) * ((k - 2 : ℕ) : ℝ)

theorem tauK_poly (hk : 3 < k) (hP : PolyCond k vv) : tauK k vv = tauS k vv := by
  unfold tauK tauS
  simp only [show ¬ k ≤ 3 by omega, ↓reduceIte]
  exact tauFun_eq (by omega) hP.1 (poly_inj hP) (polyCond_convex hk hP)

theorem tauK_three (vv : ℕ → Space) : tauK 3 vv = tau3 (vv 0) (vv 1) (vv 2) := by
  unfold tauK
  simp

theorem tauS_shift (hper : periodic vv k) (c : ℕ) :
    tauS k (fun i => vv (i + c)) = tauS k vv := by
  unfold tauS
  have hF : periodic
      (fun n => rhoFun ‖vv n‖ * dihV 0 (vv n) (vv (n + 1)) (vv (n + (k - 1)))) k := by
    intro n
    show rhoFun ‖vv (n + k)‖ * dihV 0 (vv (n + k)) (vv (n + k + 1)) (vv (n + k + (k - 1))) = _
    rw [show n + k + 1 = n + 1 + k by ring, show n + k + (k - 1) = n + (k - 1) + k by ring,
      hper (n + 1), hper (n + (k - 1)), hper n]
  have e1 : ∑ i ∈ Finset.range k,
      rhoFun ‖vv (i + c)‖ * dihV 0 (vv (i + c)) (vv (i + 1 + c)) (vv (i + (k - 1) + c)) =
      ∑ i ∈ Finset.range k, rhoFun ‖vv i‖ * dihV 0 (vv i) (vv (i + 1)) (vv (i + (k - 1))) := by
    rw [← sum_range_shift hF c]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_right_comm i 1 c, add_right_comm i (k - 1) c]
  beta_reduce
  rw [e1]

/-- The triple product of three nodes in cyclic order is not negative. -/
def Cyc (k : ℕ) (vv : ℕ → Space) : Prop :=
  ∀ a b c, a < b → b < c → c < a + k → 0 ≤ triple (vv a) (vv b) (vv c)

theorem cyc_of_poly (hk5 : k ≤ 5) (hP : PolyCond k vv) : Cyc k vv := by
  intro a b c hab hbc hca
  have T := hP.2.2.2.2
  by_cases h1 : b = a + 1
  · subst h1
    exact T a c
  by_cases h2 : c = b + 1
  · subst h2
    rw [triple_rot]
    exact T b a
  have h3 : a + k = c + 1 := by omega
  rw [← triple_rot]
  have e : vv a = vv (c + 1) := by
    rw [← h3]
    exact (hP.1 a).symm
  rw [e]
  exact T c b

/-- A polygon on some of the nodes. -/
theorem sub_poly {m : ℕ} (hm : 3 < m) (hP : PolyCond k vv) (hC : Cyc k vv) {f : ℕ → ℕ}
    (hf : ∀ i, f i < f (i + 1)) (hfm : ∀ i, f (i + m) = f i + k)
    (hd : ∀ i, dist (vv (f i)) (vv (f (i + 1))) ≤ 3.01) : PolyCond m (fun i => vv (f i)) := by
  obtain ⟨hper, hann, hd2, -, -⟩ := hP
  have m0 : 0 < m := by omega
  have mono : StrictMono f := strictMono_nat_of_lt_succ hf
  have fmul : ∀ n i, f (i + m * n) = f i + k * n := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [show i + m * (n + 1) = i + m * n + m by ring, hfm, ih]
      ring
  have red : ∀ i, f i % k = f (i % m) % k := by
    intro i
    conv_lhs => rw [← Nat.mod_add_div i m]
    rw [fmul, Nat.add_mul_mod_self_left]
  have wper : periodic (fun i => vv (f i)) m := by
    intro i
    show vv (f (i + m)) = vv (f i)
    rw [hfm, hper]
  have lo : ∀ i, i < m → f 0 ≤ f i ∧ f i < f 0 + k := by
    intro i hi
    refine ⟨mono.monotone (Nat.zero_le i), ?_⟩
    have := mono hi
    rw [← zero_add m, hfm] at this
    exact this
  refine ⟨wper, fun i => hann _, ?_, hd, ?_⟩
  · intro i j hij
    apply hd2
    intro e
    apply hij
    rw [red i, red j] at e
    obtain ⟨a1, a2⟩ := lo _ (Nat.mod_lt i m0)
    obtain ⟨b1, b2⟩ := lo _ (Nat.mod_lt j m0)
    rcases le_total (f (i % m)) (f (j % m)) with h | h
    · exact mono.injective (modeq_window e h (by omega))
    · exact (mono.injective (modeq_window e.symm h (by omega))).symm
  · intro i j
    show 0 ≤ triple (vv (f i)) (vv (f (i + 1))) (vv (f j))
    obtain ⟨t, ht, et⟩ : ∃ t, t < m ∧ (i + t) % m = j % m := by
      refine ⟨(j + (m - i % m)) % m, Nat.mod_lt _ m0, ?_⟩
      have e : i + (j + (m - i % m)) = j + m * (i / m + 1) := by
        have h1 := Nat.mod_add_div i m
        have h2 := Nat.mod_lt i m0
        rw [Nat.mul_add, Nat.mul_one]
        generalize m * (i / m) = q at *
        omega
      rw [Nat.add_mod_mod, e, Nat.add_mul_mod_self_left]
    have ej : vv (f j) = vv (f (i + t)) := (seq_same wper et).symm
    rw [ej]
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t
      · exact le_of_eq (triple_self_13 _ _).symm
      · exact le_of_eq (triple_self_23 _ _).symm
    · apply hC
      · exact hf i
      · exact mono (by omega)
      · have := mono (show i + t < i + m by omega)
        rw [hfm] at this
        exact this

theorem shift_poly (hP : PolyCond k vv) (c : ℕ) :
    PolyCond k (fun i => vv (i + c)) := by
  obtain ⟨hper, hann, hd2, hd3, hT⟩ := hP
  refine ⟨?_, fun i => hann _, ?_, ?_, ?_⟩
  · intro i
    show vv (i + k + c) = vv (i + c)
    rw [add_right_comm, hper]
  · intro i j hij
    apply hd2
    intro e
    apply hij
    have e1 := Nat.ModEq.add_right_cancel' c (show Nat.ModEq k (i + c) (j + c) from e)
    exact e1
  · intro i
    show dist (vv (i + c)) (vv (i + 1 + c)) ≤ 3.01
    rw [add_right_comm]
    exact hd3 _
  · intro i j
    show 0 ≤ triple (vv (i + c)) (vv (i + 1 + c)) (vv (j + c))
    rw [add_right_comm]
    exact hT _ _

/-- The reflected polygon. -/
theorem refl_poly (hk : 3 < k) (hP : PolyCond k vv) (c : ℕ) :
    PolyCond k (fun i => -(vv (c + (k - i % k)))) := by
  obtain ⟨hper, hann, hd2, hd3, hT⟩ := hP
  have k0 : 0 < k := by omega
  have succ_mod : ∀ i, (i % k + 1 < k ∧ (i + 1) % k = i % k + 1) ∨
      (i % k + 1 = k ∧ (i + 1) % k = 0) := by
    intro i
    have hi := Nat.mod_lt i k0
    by_cases h : i % k + 1 < k
    · left
      refine ⟨h, ?_⟩
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]
      exact Nat.mod_eq_of_lt h
    · right
      have h' : i % k + 1 = k := by omega
      refine ⟨h', ?_⟩
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), h', Nat.mod_self]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    show -(vv (c + (k - (i + k) % k))) = -(vv (c + (k - i % k)))
    rw [Nat.add_mod_right]
  · intro i
    have := annulus_norm (hann (c + (k - i % k)))
    exact mem_annulus (by rw [norm_neg]; exact this.1)
      (by rw [norm_neg, two_h0_eq']; linarith [this.2])
  · intro i j hij
    show 2 ≤ dist (-(vv (c + (k - i % k)))) (-(vv (c + (k - j % k))))
    rw [dist_neg_neg]
    apply hd2
    intro e
    apply hij
    have hi := Nat.mod_lt i k0
    have hj := Nat.mod_lt j k0
    rcases le_total (i % k) (j % k) with h | h
    · have := modeq_window e.symm (by omega) (by omega)
      omega
    · have := modeq_window e (by omega) (by omega)
      omega
  · intro i
    show dist (-(vv (c + (k - i % k)))) (-(vv (c + (k - (i + 1) % k)))) ≤ 3.01
    rw [dist_neg_neg]
    rcases succ_mod i with ⟨h, e⟩ | ⟨h, e⟩
    · rw [e, show c + (k - i % k) = c + (k - (i % k + 1)) + 1 by omega, dist_comm]
      exact hd3 _
    · rw [e, show c + (k - i % k) = c + 1 by omega, Nat.sub_zero, hper c, dist_comm]
      exact hd3 c
  · intro i j
    show 0 ≤ triple (-(vv (c + (k - i % k)))) (-(vv (c + (k - (i + 1) % k))))
      (-(vv (c + (k - j % k))))
    rw [triple_neg3, triple_swap12, neg_neg]
    rcases succ_mod i with ⟨h, e⟩ | ⟨h, e⟩
    · rw [e, show c + (k - i % k) = c + (k - (i % k + 1)) + 1 by omega]
      exact hT _ _
    · rw [e, show c + (k - i % k) = c + 1 by omega, Nat.sub_zero, hper c]
      exact hT _ _

end poly

/-! ### Configurations -/

theorem poly_of_BBs {k : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ} (hs : (mkUnadorned k d a b).IsScs)
    (hk : 3 < k) {vv : ℕ → Space} (hvv : vv ∈ (mkUnadorned k d a b).BBs) : PolyCond k vv := by
  obtain ⟨-, -, -, -, -, -, -, pa, -, -, -, -, -, -, -, a2, -, bc, -⟩ := hs
  have pa' : periodic2 a k := pa
  have a2' : ∀ i j, i < k ∧ j < k ∧ i ≠ j → 2 ≤ a i j := a2
  have bc' : ∀ i, 3 < k → b i (i + 1) ≤ cstab := bc
  have ha : ∀ i j, i % k ≠ j % k → 2 ≤ a i j := by
    intro i j h
    rw [periodic2_mod pa']
    exact a2' _ _ ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), h⟩
  have hb : ∀ i, b i (i + 1) ≤ 3.01 := fun i => by
    have := bc' i hk
    unfold cstab at this
    exact this
  exact polyCond_of_BBs hk ha hb hvv

theorem mem_BBs_poly {m : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ} {w : ℕ → Space} (hm : 3 < m)
    (hP : PolyCond m w) (pa : periodic2 a m) (pb : periodic2 b m)
    (H : ∀ i, i < m → ∀ j, j < m → a i j ≤ dist (w i) (w j) ∧ dist (w i) (w j) ≤ b i j) :
    w ∈ (mkUnadorned m d a b).BBs := by
  refine ⟨?_, hP.1, ?_, Or.inr (polyCond_convex hm hP)⟩
  · rintro _ ⟨i, rfl⟩
    exact hP.2.1 i
  · intro i j
    show a i j ≤ dist (w i) (w j) ∧ dist (w i) (w j) ≤ b i j
    rw [periodic2_mod pa, periodic2_mod pb i j, periodic_mod hP.1 i, periodic_mod hP.1 j]
    exact H _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega))

theorem tri3_periodic (p : Space × Space × Space) : periodic (tri3 p) 3 := by
  intro i
  simp [tri3, Nat.add_mod_right]

theorem mem_BBs_tri {d : ℝ} {a b : ℕ → ℕ → ℝ} {x y z : Space} (hx : x ∈ ballAnnulus)
    (hy : y ∈ ballAnnulus) (hz : z ∈ ballAnnulus) (pa : periodic2 a 3) (pb : periodic2 b 3)
    (H : ∀ i, i < 3 → ∀ j, j < 3 → a i j ≤ dist (tri3 (x, y, z) i) (tri3 (x, y, z) j) ∧
      dist (tri3 (x, y, z) i) (tri3 (x, y, z) j) ≤ b i j) :
    tri3 (x, y, z) ∈ (mkUnadorned 3 d a b).BBs := by
  have hper := tri3_periodic (x, y, z)
  refine ⟨?_, hper, ?_, Or.inl le_rfl⟩
  · rintro _ ⟨i, rfl⟩
    show tri3 (x, y, z) i ∈ ballAnnulus
    unfold tri3
    split_ifs <;> assumption
  · intro i j
    show a i j ≤ dist (tri3 (x, y, z) i) (tri3 (x, y, z) j) ∧
      dist (tri3 (x, y, z) i) (tri3 (x, y, z) j) ≤ b i j
    rw [periodic2_mod pa, periodic2_mod pb i j, periodic_mod hper i, periodic_mod hper j]
    exact H _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

theorem taustar_tri (d : ℝ) (a b : ℕ → ℕ → ℝ) (x y z : Space) :
    (mkUnadorned 3 d a b).taustar (tri3 (x, y, z)) = tau3 x y z - d := by
  rw [taustar_mk, tauK_three, tri3_012.1, tri3_012.2.1, tri3_012.2.2]

theorem taustar_poly {m : ℕ} (hm : 3 < m) {w : ℕ → Space} (hP : PolyCond m w) (d : ℝ)
    (a b : ℕ → ℕ → ℝ) : (mkUnadorned m d a b).taustar w = tauS m w - d := by
  rw [taustar_mk, tauK_poly hm hP]

end Kepler.Sample
