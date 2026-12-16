/-
Sample port: the continuity of `taustar` on the configurations of a system with a fan
(for `XWITCCN`, `local/XWITCCN.hl`).

For a configuration `vv` of a system with `3 < k` whose lower bounds are positive on distinct
residues:

* `EE_eq`: the node `vv i` has the two neighbours `vv (i+1)` and `vv (i+(k-1))`;
* `azimInFan_eq`: the angle of the fan at `vv i` is `azim 0 (vv i) (vv (i+1)) (vv (i+(k-1)))`;
* `tauFun_eq`: `tau_fun` is a sum over `i < k` of `rhoFun ‖vv i‖` times the dihedral angle
  `dihV 0 (vv i) (vv (i+1)) (vv (i+(k-1)))`, which is the angle of the fan as that is `≤ π`;
* `taustar_continuousOn`: `taustar` is continuous on `BBs`, for pointwise convergence.

`taustar_continuousOn_init`: this holds for the seven initial systems with a fan, and
`XWITCCN_of_fanLimit`: `XWITCCN_concl` follows from `FanLimit` for them.

Not Flyspeck's proof.
-/
import KeplerSample.XwitccnRed

namespace Kepler.Sample
open Set Function Real

local notation "s8" => Flyspeck.sqrt8

theorem mod_shift_ne {k i c : ℕ} (h0 : 0 < c) (hc : c < k) : i % k ≠ (i + c) % k := by
  intro h
  have h1 : i + 0 ≡ i + c [MOD k] := by
    show (i + 0) % k = (i + c) % k
    rw [add_zero]
    exact h
  have h2 := Nat.ModEq.add_left_cancel' i h1
  unfold Nat.ModEq at h2
  rw [Nat.zero_mod, Nat.mod_eq_of_lt hc] at h2
  omega

/-- A point that is not on the line of `0` and `a` has a nonzero projection. -/
theorem projA_ne {a b : Space} (h : ¬ Collinear ℝ {0, a, b}) : projA a b ≠ 0 := by
  intro hp
  unfold projA at hp
  have ha : a ≠ 0 := ne_of_not_collinear h
  have hn : inner ℝ a a ≠ 0 := fun e => ha (inner_self_eq_zero.1 e)
  apply h
  refine (collinear_iff_of_mem (p₀ := (0 : Space)) (by simp)).2 ⟨a, ?_⟩
  intro p hp'
  simp only [mem_insert_iff, mem_singleton_iff] at hp'
  rcases hp' with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨inner ℝ p a / inner ℝ a a, ?_⟩
    have e : inner ℝ a a • p = inner ℝ p a • a := sub_eq_zero.1 hp
    rw [vadd_eq_add, add_zero, div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hn,
      one_smul]

theorem continuous_rhoFun : Continuous rhoFun := by
  unfold rhoFun
  fun_prop

/-! ### The fan of a periodic sequence -/

section seq
variable {vv : ℕ → Space} {k : ℕ}

theorem seq_same (hper : periodic vv k) {i j : ℕ} (h : i % k = j % k) : vv i = vv j := by
  have hm : ∀ t, vv (t % k) = vv t := (show Function.Periodic vv k from hper).map_mod_nat
  rw [← hm i, h, hm j]

theorem EE_eq (hk : 3 ≤ k) (hper : periodic vv k)
    (hinj : ∀ i j, vv i = vv j → i % k = j % k) (i : ℕ) :
    EE (vv i) (Scs.edges vv) = {vv (i + 1), vv (i + (k - 1))} := by
  ext w
  rw [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hm' : ({vv m, vv (m + 1)} : Set Space) = {vv i, w} := hm
    rcases pair_eq_pair_iff.1 hm' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left
      rw [← e2]
      exact seq_same hper
        (show (m + 1) % k = (i + 1) % k from Nat.ModEq.add_right 1 (hinj _ _ e1))
    · right
      rw [← e1]
      have h1 : (m + 1) % k = i % k := hinj _ _ e2
      have h2 : (m + 1 + (k - 1)) % k = (i + (k - 1)) % k := Nat.ModEq.add_right (k - 1) h1
      rw [show m + 1 + (k - 1) = m + k by omega, Nat.add_mod_right] at h2
      exact seq_same hper h2
  · rintro (rfl | rfl)
    · exact ⟨i, rfl⟩
    · refine ⟨i + (k - 1), ?_⟩
      show ({vv (i + (k - 1)), vv (i + (k - 1) + 1)} : Set Space) = {vv i, vv (i + (k - 1))}
      rw [show i + (k - 1) + 1 = i + k by omega, hper i, pair_comm]

theorem next_ne (hk : 3 ≤ k) (hinj : ∀ i j, vv i = vv j → i % k = j % k) (i : ℕ) :
    vv (i + 1) ≠ vv (i + (k - 1)) := by
  intro e
  have h := hinj _ _ e
  rw [show i + (k - 1) = i + 1 + (k - 2) by omega] at h
  exact mod_shift_ne (by omega) (by omega) h

theorem azimInFan_eq (hk : 3 ≤ k) (hper : periodic vv k)
    (hinj : ∀ i j, vv i = vv j → i % k = j % k)
    (hfan : FAN 0 (Scs.nodes vv) (Scs.edges vv)) (i : ℕ) :
    azimInFan (vv i, vv (i + 1)) (Scs.edges vv) =
      azim 0 (vv i) (vv (i + 1)) (vv (i + (k - 1))) := by
  have hE := EE_eq hk hper hinj i
  have hne := next_ne hk hinj i
  have hcy := fan_cyclicAt hfan (vv i)
  have hmem : vv (i + 1) ∈ EE (vv i) (Scs.edges vv) := by
    rw [hE]
    exact mem_insert _ _
  have hns : ¬ EE (vv i) (Scs.edges vv) ⊆ {vv (i + 1)} := by
    intro h
    have : vv (i + (k - 1)) ∈ EE (vv i) (Scs.edges vv) := by
      rw [hE]
      exact mem_insert_of_mem _ rfl
    exact hne (h this).symm
  obtain ⟨s1, s2, -⟩ := azimCycle_spec hcy hmem hns
  have s3 : azimCycle (EE (vv i) (Scs.edges vv)) 0 (vv i) (vv (i + 1)) = vv (i + (k - 1)) := by
    rcases hE.subset s2 with h | h
    · exact absurd h s1
    · exact h
  show (if 1 < (EE (vv i) (Scs.edges vv)).ncard then
      azim 0 (vv i) (vv (i + 1)) (azimCycle (EE (vv i) (Scs.edges vv)) 0 (vv i) (vv (i + 1)))
    else 2 * π) = _
  rw [if_pos (by rw [hE, ncard_pair hne]; norm_num), s3]

/-- The neighbours of `vv i` are not on the line of `0` and `vv i`. -/
theorem seq_not_collinear (hk : 3 ≤ k) (hper : periodic vv k)
    (hinj : ∀ i j, vv i = vv j → i % k = j % k)
    (hfan : FAN 0 (Scs.nodes vv) (Scs.edges vv)) (i : ℕ) :
    ¬ Collinear ℝ {0, vv i, vv (i + 1)} ∧ ¬ Collinear ℝ {0, vv i, vv (i + (k - 1))} := by
  have hE := EE_eq hk hper hinj i
  have hcy := fan_cyclicAt hfan (vv i)
  exact ⟨hcy.2.1 _ (by rw [hE]; exact mem_insert _ _),
    hcy.2.1 _ (by rw [hE]; exact mem_insert_of_mem _ rfl)⟩

theorem tauFun_eq (hk : 3 ≤ k) (hper : periodic vv k)
    (hinj : ∀ i j, vv i = vv j → i % k = j % k)
    (hc : convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv)) :
    tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) =
      ∑ i ∈ Finset.range k, rhoFun ‖vv i‖ * dihV 0 (vv i) (vv (i + 1)) (vv (i + (k - 1))) -
        (π + sol0) * ((k - 2 : ℕ) : ℝ) := by
  have hfan : FAN 0 (Scs.nodes vv) (Scs.edges vv) := hc.1.1
  have hkpos : 0 < k := by omega
  have hd : Scs.darts vv = (fun i => (vv i, vv (i + 1))) '' (Finset.range k : Set ℕ) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i % k, by simpa using Nat.mod_lt i hkpos, ?_⟩
      show (vv (i % k), vv (i % k + 1)) = (vv i, vv (i + 1))
      rw [seq_same hper (Nat.mod_mod _ _), seq_same hper (Nat.mod_add_mod i k 1)]
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩
  have inj : InjOn (fun i => (vv i, vv (i + 1))) (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < k := by simpa using hi
    have hj' : j < k := by simpa using hj
    have := hinj i j (Prod.mk.inj hij).1
    rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this
  have hcard : (Scs.darts vv).ncard = k := by
    rw [hd, inj.ncard_image, ncard_coe_finset, Finset.card_range]
  unfold tauFun
  rw [hcard]
  congr 1
  rw [hd, finsum_mem_image inj, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun i _ => ?_
  show rhoFun ‖vv i‖ * azimInFan (vv i, vv (i + 1)) (Scs.edges vv) = _
  obtain ⟨n1, n2⟩ := seq_not_collinear hk hper hinj hfan i
  have hle : azimInFan (vv i, vv (i + 1)) (Scs.edges vv) ≤ π := (hc.2 _ ⟨i, rfl⟩).1
  rw [azimInFan_eq hk hper hinj hfan i] at hle ⊢
  rw [azim_eq_dihV n1 n2 hle]

end seq

/-! ### Continuity -/

section cont
variable {k : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ}

theorem BBs_inj (hpos : ∀ i j, i % k ≠ j % k → 0 < a i j) {vv : ℕ → Space}
    (hvv : vv ∈ (mkUnadorned k d a b).BBs) : ∀ i j, vv i = vv j → i % k = j % k := by
  intro i j e
  by_contra hne
  have h1 : a i j ≤ dist (vv i) (vv j) := (hvv.2.2.1 i j).1
  rw [e, dist_self] at h1
  linarith [hpos i j hne]

theorem BBs_convex (hk : 3 < k) {vv : ℕ → Space} (hvv : vv ∈ (mkUnadorned k d a b).BBs) :
    convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) := by
  rcases hvv.2.2.2 with h | h
  · exact absurd (show k ≤ 3 from h) (by omega)
  · exact h

/-- `taustar` is continuous on the configurations. -/
theorem taustar_continuousOn (hk : 3 < k) (hpos : ∀ i j, i % k ≠ j % k → 0 < a i j) :
    ContinuousOn (mkUnadorned k d a b).taustar (mkUnadorned k d a b).BBs := by
  have hterm : ∀ i, ContinuousOn (fun vv : ℕ → Space =>
      rhoFun ‖vv i‖ * dihV 0 (vv i) (vv (i + 1)) (vv (i + (k - 1))))
      (mkUnadorned k d a b).BBs := by
    intro i
    intro vv hvv
    apply ContinuousAt.continuousWithinAt
    have hper : periodic vv k := hvv.2.1
    have hinj := BBs_inj hpos hvv
    obtain ⟨n1, n2⟩ := seq_not_collinear (by omega) hper hinj (BBs_convex hk hvv).1.1 i
    have c1 : ContinuousAt (fun vv : ℕ → Space => rhoFun ‖vv i‖) vv :=
      (continuous_rhoFun.comp (continuous_apply i).norm).continuousAt
    have c2 : Continuous fun vv : ℕ → Space => (vv i, vv (i + 1), vv (i + (k - 1))) :=
      (continuous_apply i).prodMk ((continuous_apply (i + 1)).prodMk
        (continuous_apply (i + (k - 1))))
    have c3 : ContinuousAt
        (fun vv : ℕ → Space => dihV 0 (vv i) (vv (i + 1)) (vv (i + (k - 1)))) vv :=
      ContinuousAt.comp (g := fun q : Space × Space × Space => dihV 0 q.1 q.2.1 q.2.2)
        (f := fun vv : ℕ → Space => (vv i, vv (i + 1), vv (i + (k - 1)))) (x := vv)
        (dihV_continuousAt (q := (vv i, vv (i + 1), vv (i + (k - 1)))) (projA_ne n1)
          (projA_ne n2)) c2.continuousAt
    exact c1.mul c3
  have hG : ContinuousOn (fun vv : ℕ → Space =>
      ∑ i ∈ Finset.range k, rhoFun ‖vv i‖ * dihV 0 (vv i) (vv (i + 1)) (vv (i + (k - 1))) -
        (π + sol0) * ((k - 2 : ℕ) : ℝ) - d) (mkUnadorned k d a b).BBs := by
    have hS : ContinuousOn (fun vv : ℕ → Space => ∑ i ∈ Finset.range k,
        rhoFun ‖vv i‖ * dihV 0 (vv i) (vv (i + 1)) (vv (i + (k - 1))))
        (mkUnadorned k d a b).BBs := by
      apply continuousOn_finsetSum
      intro i _
      exact hterm i
    exact (hS.sub continuousOn_const).sub continuousOn_const
  refine hG.congr fun vv hvv => ?_
  show (mkUnadorned k d a b).taustar vv = _
  rw [taustar_unadorned hk, tauFun_eq (k := k) (by omega) (show periodic vv k from hvv.2.1)
    (BBs_inj hpos hvv) (BBs_convex hk hvv)]

end cont

/-! ### The initial systems -/

theorem csAdj_pos {k : ℕ} {a1 a2 : ℝ} (h1 : 0 < a1) (h2 : 0 < a2) {i j : ℕ}
    (h : i % k ≠ j % k) : 0 < csAdj k a1 a2 i j := by
  unfold csAdj
  rw [if_neg h]
  split_ifs <;> assumption

theorem two_h0_pos : (0 : ℝ) < 2 * h0 := by
  unfold h0
  norm_num

theorem sqrt8_pos : (0 : ℝ) < s8 := by
  unfold Flyspeck.sqrt8 Flyspeck.hsqrt
  rw [if_pos (by norm_num)]
  exact Real.sqrt_pos.2 (by norm_num)

theorem funlist_pos_5I3 {i j : ℕ} (h : i % 5 ≠ j % 5) :
    0 < funlist [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0),
      ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5 i j := by
  have hh := two_h0_pos
  rw [funlist_mod]
  have hr : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hs : j % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize i % 5 = r at h hr ⊢
  generalize j % 5 = s at h hs ⊢
  interval_cases r <;> interval_cases s <;>
    first
    | exact absurd rfl h
    | (simp [funlist, psort, assocD]; done)
    | (simp [funlist, psort, assocD]; linarith)

theorem funlist_pos_4I3 {i j : ℕ} (h : i % 4 ≠ j % 4) :
    0 < funlist [((0, 1), 2 * h0), ((0, 2), s8), ((1, 3), s8)] 2 4 i j := by
  have hh := two_h0_pos
  have h8 := sqrt8_pos
  rw [funlist_mod]
  have hr : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hs : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize i % 4 = r at h hr ⊢
  generalize j % 4 = s at h hs ⊢
  interval_cases r <;> interval_cases s <;>
    first
    | exact absurd rfl h
    | (simp [funlist, psort, assocD]; done)
    | (simp [funlist, psort, assocD]; linarith)

/-- `taustar` is continuous on the configurations of the initial systems with a fan. -/
theorem taustar_continuousOn_init {s : Scs} (hs : s ∈ sInitList) (hk : 3 < s.k) :
    ContinuousOn s.taustar s.BBs := by
  have hh := two_h0_pos
  have h8 := sqrt8_pos
  simp only [sInitList, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact taustar_continuousOn (by norm_num) fun i j h => csAdj_pos (by norm_num) hh h
  · exact taustar_continuousOn (by norm_num) fun i j h => csAdj_pos (by norm_num) hh h
  · exact taustar_continuousOn (by norm_num) fun i j h => csAdj_pos (by norm_num) hh h
  · exact absurd hk (by show ¬ (3 : ℕ) < 3; norm_num)
  · exact taustar_continuousOn (by norm_num) fun i j h => csAdj_pos (by norm_num) h8 h
  · exact taustar_continuousOn (by norm_num) fun i j h =>
      csAdj_pos (by norm_num) (by norm_num) h
  · exact taustar_continuousOn (by norm_num) fun i j h => funlist_pos_5I3 h
  · exact taustar_continuousOn (by norm_num) fun i j h => funlist_pos_4I3 h

/-- `XWITCCN`, from the limits of the configurations being convex local fans. -/
theorem XWITCCN_of_fanLimit (H : ∀ s ∈ sInitList, 3 < s.k → s.FanLimit) : XWITCCN_concl :=
  XWITCCN_of_fan fun s hs hk => ⟨H s hs hk, taustar_continuousOn_init hs hk⟩

end Kepler.Sample
