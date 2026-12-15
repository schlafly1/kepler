/-
Sample port: `ZITHLQN` (`local/ZITHLQN.hl`): if `taustar` is nonnegative on the configurations
of the eight initial systems, the main estimate `lpMainEstimate` holds.

Each of the six conclusions of the main estimate is about a convex local fan (or a triangle) with
bounds on the lengths of its edges and diagonals.  The cyclic enumeration `vv` of the fan
(`localFan_enum`) is a configuration of the matching initial system:

| conclusion | system |
|---|---|
| `JEJTVGB_std_concl` | `scs_4I1`, `scs_5I1`, `scs_6I1` |
| `JEJTVGB_std3_concl` | `scs_3I1` |
| `JEJTVGB_pent_diag_concl` | `scs_5I2` |
| `JEJTVGB_pent_pro_concl` | `scs_5I3` |
| `JEJTVGB_quad_pro_concl` | `scs_4I3` |
| `JEJTVGB_quad_diag_concl` | `scs_4I2` |

and `taustar` of it is `tau_fun` minus the constant of the system.
-/
import KeplerSample.LocalEnum

namespace Kepler.Sample
open Set Function

local notation "s8" => Flyspeck.sqrt8

/-! ### Systems without markings -/

theorem dsv_unadorned (k : ℕ) (d : ℝ) (a b : ℕ → ℕ → ℝ) (vv : ℕ → Space) :
    (mkUnadorned k d a b).dsv vv = d := by
  unfold Scs.dsv mkUnadorned
  simp

theorem taustar_unadorned {k : ℕ} (hk : 3 < k) (d : ℝ) (a b : ℕ → ℕ → ℝ) (vv : ℕ → Space) :
    (mkUnadorned k d a b).taustar vv =
      tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) - d := by
  unfold Scs.taustar
  rw [dsv_unadorned]
  exact if_neg (by show ¬ k ≤ 3; omega)

theorem funlist_mod (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k i j : ℕ) :
    funlist data d k i j = funlist data d k (i % k) (j % k) := by
  unfold funlist psort
  simp [Nat.mod_mod]

theorem mem_annulus {v : Space} (h1 : 2 ≤ ‖v‖) (h2 : ‖v‖ ≤ 2 * h0) : v ∈ ballAnnulus := by
  unfold ballAnnulus
  simp only [mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]
  unfold h0 at h2
  exact ⟨h2, h1⟩

/-! ### Cyclic enumerations -/

/-- The residues `r`, `s` modulo `n` are consecutive. -/
@[reducible] def adjRes (n r s : ℕ) : Prop := s = (r + 1) % n ∨ (s + 1) % n = r

/-- A cyclic enumeration of `(V, E, FF)`. -/
structure Enum (V : Set Space) (E : Set (Set Space)) (FF : Set (Space × Space))
    (vv : ℕ → Space) : Prop where
  per : periodic vv V.ncard
  inj : ∀ i j, vv i = vv j → i % V.ncard = j % V.ncard
  nodes : Scs.nodes vv = V
  edges : Scs.edges vv = E
  darts : Scs.darts vv = FF
  pos : 0 < V.ncard

namespace Enum
variable {V : Set Space} {E : Set (Set Space)} {FF : Set (Space × Space)} {vv : ℕ → Space}

theorem mod (en : Enum V E FF vv) (i : ℕ) : vv (i % V.ncard) = vv i :=
  (show Function.Periodic vv V.ncard from en.per).map_mod_nat i

theorem mem (en : Enum V E FF vv) (i : ℕ) : vv i ∈ V := by
  rw [← en.nodes]
  exact ⟨i, rfl⟩

theorem same (en : Enum V E FF vv) {i j : ℕ} (h : i % V.ncard = j % V.ncard) : vv i = vv j := by
  rw [← en.mod i, h, en.mod j]

theorem adjE (en : Enum V E FF vv) {i j : ℕ}
    (h : adjRes V.ncard (i % V.ncard) (j % V.ncard)) : ({vv i, vv j} : Set Space) ∈ E := by
  rw [← en.edges]
  rcases h with h | h
  · rw [Nat.mod_add_mod] at h
    refine ⟨i, ?_⟩
    show ({vv i, vv (i + 1)} : Set Space) = _
    rw [en.same h]
  · rw [Nat.mod_add_mod] at h
    refine ⟨j, ?_⟩
    show ({vv j, vv (j + 1)} : Set Space) = _
    rw [en.same h, pair_comm]

theorem notE (en : Enum V E FF vv) {i j : ℕ}
    (h : ¬ adjRes V.ncard (i % V.ncard) (j % V.ncard)) : ({vv i, vv j} : Set Space) ∉ E := by
  intro hE
  rw [← en.edges] at hE
  obtain ⟨m, hm⟩ := hE
  have hm' : ({vv m, vv (m + 1)} : Set Space) = {vv i, vv j} := hm
  apply h
  rcases pair_eq_pair_iff.1 hm' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have a1 : m % V.ncard = i % V.ncard := en.inj _ _ e1
    have a2 : (m + 1) % V.ncard = j % V.ncard := en.inj _ _ e2
    left
    rw [Nat.mod_add_mod, ← a2]
    exact (Nat.ModEq.add_right 1 a1 : (m + 1) % V.ncard = (i + 1) % V.ncard)
  · have a1 : m % V.ncard = j % V.ncard := en.inj _ _ e1
    have a2 : (m + 1) % V.ncard = i % V.ncard := en.inj _ _ e2
    right
    rw [Nat.mod_add_mod, ← a2]
    exact ((Nat.ModEq.add_right 1 a1 : (m + 1) % V.ncard = (j + 1) % V.ncard)).symm

theorem upper6 (en : Enum V E FF vv) (hV : V ⊆ ballAnnulus) (i j : ℕ) :
    dist (vv i) (vv j) ≤ 6 := by
  have h1 := (annulus_bounds hV (en.mem i)).2
  have h2 := (annulus_bounds hV (en.mem j)).2
  have h3 := dist_triangle (vv i) 0 (vv j)
  rw [dist_comm 0 (vv j)] at h3
  linarith

/-- The bounds of a system `cs_adj`. -/
theorem csAdj_bounds (en : Enum V E FF vv) (hV : V ⊆ ballAnnulus) {a1 b1 a2 : ℝ}
    (hadj : ∀ v w, ({v, w} : Set Space) ∈ E → a1 ≤ dist v w ∧ dist v w ≤ b1)
    (hdiag : ∀ v w, v ≠ w ∧ v ∈ V ∧ w ∈ V ∧ ({v, w} : Set Space) ∉ E → a2 ≤ dist v w)
    (i j : ℕ) :
    csAdj V.ncard a1 a2 i j ≤ dist (vv i) (vv j) ∧
      dist (vv i) (vv j) ≤ csAdj V.ncard b1 6 i j := by
  have hiff : (j % V.ncard = (i + 1) % V.ncard ∨ (j + 1) % V.ncard = i % V.ncard) ↔
      adjRes V.ncard (i % V.ncard) (j % V.ncard) := by
    unfold adjRes
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
  unfold csAdj
  by_cases h1 : i % V.ncard = j % V.ncard
  · rw [if_pos h1, if_pos h1, en.same h1, dist_self]
    exact ⟨le_rfl, le_rfl⟩
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : j % V.ncard = (i + 1) % V.ncard ∨ (j + 1) % V.ncard = i % V.ncard
    · rw [if_pos h2, if_pos h2]
      exact hadj _ _ (en.adjE (hiff.1 h2))
    · rw [if_neg h2, if_neg h2]
      exact ⟨hdiag _ _ ⟨fun e => h1 (en.inj _ _ e), en.mem i, en.mem j,
        en.notE fun h => h2 (hiff.2 h)⟩, en.upper6 hV i j⟩

/-- The enumeration that starts at `vv m`. -/
theorem shift (en : Enum V E FF vv) (m : ℕ) : Enum V E FF (fun i => vv (i + m)) := by
  have sh : ∀ i, vv (i + m * (V.ncard - 1) + m) = vv i := by
    intro i
    have e : i + m * (V.ncard - 1) + m = i + m * V.ncard := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero en.pos.ne'
      rw [ht, Nat.succ_sub_one, Nat.mul_succ]
      ring
    rw [e]
    exact ((show Function.Periodic vv V.ncard from en.per).nat_mul m) i
  refine ⟨fun i => ?_, fun i j e => ?_, ?_, ?_, ?_, en.pos⟩
  · show vv (i + V.ncard + m) = vv (i + m)
    rw [add_right_comm]
    exact en.per _
  · exact Nat.ModEq.add_right_cancel' m (en.inj _ _ e)
  · rw [← en.nodes]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i + m, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i + m * (V.ncard - 1), sh i⟩
  · rw [← en.edges]
    ext e
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i + m, ?_⟩
      show ({vv (i + m), vv (i + m + 1)} : Set Space) = {vv (i + m), vv (i + 1 + m)}
      rw [add_right_comm]
    · rintro ⟨i, rfl⟩
      refine ⟨i + m * (V.ncard - 1), ?_⟩
      show ({vv (i + m * (V.ncard - 1) + m), vv (i + m * (V.ncard - 1) + 1 + m)} : Set Space) =
        {vv i, vv (i + 1)}
      rw [sh i, show i + m * (V.ncard - 1) + 1 + m = i + 1 + m * (V.ncard - 1) + m by ring,
        sh (i + 1)]
  · rw [← en.darts]
    ext e
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i + m, ?_⟩
      show (vv (i + m), vv (i + m + 1)) = (vv (i + m), vv (i + 1 + m))
      rw [add_right_comm]
    · rintro ⟨i, rfl⟩
      refine ⟨i + m * (V.ncard - 1), ?_⟩
      show (vv (i + m * (V.ncard - 1) + m), vv (i + m * (V.ncard - 1) + 1 + m)) =
        (vv i, vv (i + 1))
      rw [sh i, show i + m * (V.ncard - 1) + 1 + m = i + 1 + m * (V.ncard - 1) + m by ring,
        sh (i + 1)]

/-- The distances of an enumeration that starts with the long edge `{v0, w0}`. -/
theorem pro_facts (en : Enum V E FF vv) (hV : V ⊆ ballAnnulus) (h2 : 2 ≤ V.ncard)
    {v0 w0 : Space} {lo : ℝ} (h01 : ({vv 0, vv 1} : Set Space) = {v0, w0})
    (hadj : ∀ v w, ({v, w} : Set Space) ∈ E ∧ ({v, w} : Set Space) ≠ {v0, w0} →
      2 ≤ dist v w ∧ dist v w ≤ 2 * h0)
    (hdiag : ∀ v w, v ≠ w ∧ v ∈ V ∧ w ∈ V ∧ ({v, w} : Set Space) ∉ E → lo ≤ dist v w)
    (h0lo : 2 * h0 ≤ dist v0 w0) (h0hi : dist v0 w0 ≤ s8) (i j : ℕ) :
    (i % V.ncard = j % V.ncard → dist (vv i) (vv j) = 0) ∧
      ((i % V.ncard = 0 ∧ j % V.ncard = 1) ∨ (i % V.ncard = 1 ∧ j % V.ncard = 0) →
        2 * h0 ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s8) ∧
      (adjRes V.ncard (i % V.ncard) (j % V.ncard) ∧
          ¬ ((i % V.ncard = 0 ∧ j % V.ncard = 1) ∨ (i % V.ncard = 1 ∧ j % V.ncard = 0)) →
        2 ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ 2 * h0) ∧
      (i % V.ncard ≠ j % V.ncard ∧ ¬ adjRes V.ncard (i % V.ncard) (j % V.ncard) →
        lo ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ 6) := by
  have d01 : dist (vv 0) (vv 1) = dist v0 w0 := by
    rcases pair_eq_pair_iff.1 h01 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b, dist_comm]
  have m0 : 0 % V.ncard = 0 := Nat.zero_mod _
  have m1 : 1 % V.ncard = 1 := Nat.mod_eq_of_lt (by omega)
  have z0 : ∀ t, t % V.ncard = 0 → vv t = vv 0 := fun t ht => en.same (by rw [ht, m0])
  have z1 : ∀ t, t % V.ncard = 1 → vv t = vv 1 := fun t ht => en.same (by rw [ht, m1])
  refine ⟨fun h => ?_, ?_, ?_, ?_⟩
  · rw [en.same h, dist_self]
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · rw [z0 i a, z1 j b, d01]
      exact ⟨h0lo, h0hi⟩
    · rw [z1 i a, z0 j b, dist_comm, d01]
      exact ⟨h0lo, h0hi⟩
  · rintro ⟨ha, hns⟩
    refine hadj _ _ ⟨en.adjE ha, fun e => hns ?_⟩
    rw [← h01] at e
    rcases pair_eq_pair_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
    · left
      have a' := en.inj _ _ a
      have b' := en.inj _ _ b
      rw [m0] at a'
      rw [m1] at b'
      exact ⟨a', b'⟩
    · right
      have a' := en.inj _ _ a
      have b' := en.inj _ _ b
      rw [m1] at a'
      rw [m0] at b'
      exact ⟨a', b'⟩
  · rintro ⟨hne, hna⟩
    exact ⟨hdiag _ _ ⟨fun e => hne (en.inj _ _ e), en.mem i, en.mem j, en.notE hna⟩,
      en.upper6 hV i j⟩

end Enum

theorem exists_enum {V : Set Space} {E : Set (Set Space)} {FF : Set (Space × Space)}
    (h : convexLocalFan V E FF) : ∃ vv, Enum V E FF vv := by
  obtain ⟨vv, h1, h2, h3, h4, h5, h6⟩ := localFan_enum h.1
  exact ⟨vv, h1, h2, h3, h4, h5, h6⟩

/-! ### The conclusions -/

section main
variable (H : ∀ s ∈ sInitList, ∀ vv ∈ s.BBs, 0 ≤ s.taustar vv)
include H

/-- The enumeration of a fan is a configuration of an initial system. -/
theorem main_case {V : Set Space} {E : Set (Set Space)} {FF : Set (Space × Space)}
    {vv : ℕ → Space} (hc : convexLocalFan V E FF) (hV : V ⊆ ballAnnulus) (en : Enum V E FF vv)
    {k : ℕ} (hk : V.ncard = k) (h3 : 3 < k) {d : ℝ} {a b : ℕ → ℕ → ℝ}
    (hs : mkUnadorned k d a b ∈ sInitList)
    (hb : ∀ i j, a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ b i j) :
    d ≤ tauFun V E FF := by
  have hmem : vv ∈ (mkUnadorned k d a b).BBs :=
    ⟨by rw [en.nodes]; exact hV, by rw [← hk]; exact en.per, hb,
      Or.inr (by rw [en.nodes, en.edges, en.darts]; exact hc)⟩
  have := H _ hs vv hmem
  rw [taustar_unadorned h3, en.nodes, en.edges, en.darts] at this
  linarith

theorem zith_std : JEJTVGB_std_concl := by
  rintro V E FF ⟨hc, -, hV, h4, h6, hdiag, hadj⟩
  obtain ⟨vv, en⟩ := exists_enum hc
  have hb := en.csAdj_bounds hV hadj hdiag
  obtain h | h | h : V.ncard = 4 ∨ V.ncard = 5 ∨ V.ncard = 6 := by omega
  · refine main_case H hc hV en rfl (by omega) ?_ hb
    rw [h]
    show scs_4I1 ∈ sInitList
    simp [sInitList]
  · refine main_case H hc hV en rfl (by omega) ?_ hb
    rw [h]
    show scs_5I1 ∈ sInitList
    simp [sInitList]
  · refine main_case H hc hV en rfl (by omega) ?_ hb
    rw [h]
    show scs_6I1 ∈ sInitList
    simp [sInitList]

theorem zith_pent_diag : JEJTVGB_pent_diag_concl := by
  rintro V E FF ⟨hc, -, hV, h5, hdiag, hadj⟩
  obtain ⟨vv, en⟩ := exists_enum hc
  have hb := en.csAdj_bounds hV hadj hdiag
  rw [h5] at hb
  exact main_case H hc hV en h5 (by omega) (show scs_5I2 ∈ sInitList by simp [sInitList]) hb

theorem zith_quad_diag : JEJTVGB_quad_diag_concl := by
  rintro V E FF ⟨hc, -, hV, h4, hdiag, hadj⟩
  obtain ⟨vv, en⟩ := exists_enum hc
  have hb := en.csAdj_bounds hV hadj hdiag
  rw [h4] at hb
  exact main_case H hc hV en h4 (by omega) (show scs_4I2 ∈ sInitList by simp [sInitList]) hb

/-- An enumeration that starts with a given edge. -/
theorem exists_enum_at {V : Set Space} {E : Set (Set Space)} {FF : Set (Space × Space)}
    (hc : convexLocalFan V E FF) {v0 w0 : Space} (he : ({v0, w0} : Set Space) ∈ E) :
    ∃ vv, Enum V E FF vv ∧ ({vv 0, vv 1} : Set Space) = {v0, w0} := by
  obtain ⟨vv, en⟩ := exists_enum hc
  rw [← en.edges] at he
  obtain ⟨m, hm⟩ := he
  refine ⟨_, en.shift m, ?_⟩
  show ({vv (0 + m), vv (1 + m)} : Set Space) = {v0, w0}
  rw [zero_add, add_comm 1 m]
  exact hm

theorem zith_pent_pro : JEJTVGB_pent_pro_concl := by
  rintro V E FF ⟨hc, -, hV, h5, hdiag, v0, w0, hadj, he, h0lo, h0hi⟩
  obtain ⟨vv, en, h01⟩ := exists_enum_at H hc he
  refine main_case H hc hV en h5 (by omega) (show scs_5I3 ∈ sInitList by simp [sInitList]) ?_
  intro i j
  have F := en.pro_facts hV (by omega) h01 hadj hdiag h0lo h0hi i j
  rw [h5] at F
  rw [funlist_mod _ _ 5 i j, funlist_mod _ _ 5 i j]
  have hr : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hs : j % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize i % 5 = r at F hr ⊢
  generalize j % 5 = s at F hs ⊢
  obtain ⟨t1, t2, t3, t4⟩ := F
  interval_cases r <;> interval_cases s <;>
    first
    | (rw [t1 rfl]; simp [funlist, psort, assocD]; done)
    | (simp [funlist, psort, assocD]
       first
       | exact t2 (by decide)
       | exact t3 (by decide)
       | exact t4 (by decide))

theorem zith_quad_pro : JEJTVGB_quad_pro_concl := by
  rintro V E FF ⟨hc, -, hV, h4, hdiag, v0, w0, hadj, he, h0lo, h0hi⟩
  obtain ⟨vv, en, h01⟩ := exists_enum_at H hc he
  refine main_case H hc hV en h4 (by omega) (show scs_4I3 ∈ sInitList by simp [sInitList]) ?_
  intro i j
  have F := en.pro_facts hV (by omega) h01 hadj hdiag h0lo h0hi i j
  rw [h4] at F
  rw [funlist_mod _ _ 4 i j, funlist_mod _ _ 4 i j]
  have hr : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hs : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize i % 4 = r at F hr ⊢
  generalize j % 4 = s at F hs ⊢
  obtain ⟨t1, t2, t3, t4⟩ := F
  interval_cases r <;> interval_cases s <;>
    first
    | (rw [t1 rfl]; simp [funlist, psort, assocD]; done)
    | (simp [funlist, psort, assocD]
       first
       | exact t2 (by decide)
       | exact t3 (by decide)
       | exact t4 (by decide))

theorem zith_std3 : JEJTVGB_std3_concl := by
  rintro v1 v2 v3 ⟨a1, a2, a3, b1, b2, b3, c12, c13, c23, e12, e13, e23⟩
  obtain ⟨vv, hvv⟩ : ∃ vv : ℕ → Space,
      ∀ i, vv i = if i % 3 = 0 then v1 else if i % 3 = 1 then v2 else v3 := ⟨_, fun _ => rfl⟩
  have c21 : 2 ≤ dist v2 v1 := by rwa [dist_comm]
  have c31 : 2 ≤ dist v3 v1 := by rwa [dist_comm]
  have c32 : 2 ≤ dist v3 v2 := by rwa [dist_comm]
  have e21 : dist v2 v1 ≤ 2 * h0 := by rwa [dist_comm]
  have e31 : dist v3 v1 ≤ 2 * h0 := by rwa [dist_comm]
  have e32 : dist v3 v2 ≤ 2 * h0 := by rwa [dist_comm]
  have hmem : vv ∈ scs_3I1.BBs := by
    refine ⟨?_, ?_, ?_, Or.inl le_rfl⟩
    · rintro _ ⟨i, rfl⟩
      rw [hvv]
      split_ifs
      · exact mem_annulus a1 b1
      · exact mem_annulus a2 b2
      · exact mem_annulus a3 b3
    · intro i
      show vv (i + 3) = vv i
      rw [hvv, hvv, Nat.add_mod_right]
    · intro i j
      show csAdj 3 2 (2 * h0) i j ≤ dist (vv i) (vv j) ∧
        dist (vv i) (vv j) ≤ csAdj 3 (2 * h0) 6 i j
      rw [hvv i, hvv j]
      unfold csAdj
      rw [← Nat.mod_add_mod i 3 1, ← Nat.mod_add_mod j 3 1]
      have hr : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hs : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
      generalize i % 3 = r at hr ⊢
      generalize j % 3 = s at hs ⊢
      interval_cases r <;> interval_cases s <;> simp <;>
        first
        | done
        | exact ⟨by assumption, by assumption⟩
  have hH := H scs_3I1 (by simp [sInitList]) vv hmem
  have e : scs_3I1.taustar vv = tau3 (vv 0) (vv 1) (vv 2) - dTame 3 := by
    unfold Scs.taustar
    rw [show scs_3I1 = mkUnadorned 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6)
      from rfl, dsv_unadorned]
    exact if_pos le_rfl
  have ev0 : vv 0 = v1 := by rw [hvv]; simp
  have ev1 : vv 1 = v2 := by rw [hvv]; simp
  have ev2 : vv 2 = v3 := by rw [hvv]; simp
  have ed : dTame 3 = 0 := by unfold dTame; simp
  rw [e, ev0, ev1, ev2, ed] at hH
  linarith

/-- `ZITHLQN`. -/
theorem ZITHLQN : lpMainEstimate :=
  ⟨zith_std H, zith_std3 H, zith_pent_diag H, zith_pent_pro H, zith_quad_pro H,
    zith_quad_diag H⟩

end main

end Kepler.Sample
