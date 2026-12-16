/-
Sample port: the closed conditions of a configuration with a fan (for `CLOSED_SY`,
`local/WJSCPRO.hl`), and the reduction of `XWITCCN` to one statement about sequences.

* `PolyCond k vv`: `vv` has period `k`, its points are in the annulus, points of distinct
  residues are at least `2` apart, consecutive points are at most `3.01` (`cstab`) apart, and
  every point is on the nonnegative side of every edge: `0 ≤ triple (vv i) (vv (i+1)) (vv j)`.
* `isClosed_polyCond`: these conditions are closed for pointwise convergence.
* `polyCond_of_BBs`: a configuration of a system with `3 < k` whose bounds give the two
  conditions on the distances satisfies them.  The sign of the triple products is the condition
  of convexity (angle at most `π`, every node in the wedge).
* `Criterion`: a sequence with `PolyCond k vv`, `3 < k`, is a convex local fan.  Stated, not
  proved here.
* `XWITCCN_of_criterion : Criterion → XWITCCN_concl`.

Not Flyspeck's proof, which takes limits of sequences of configurations.
-/
import KeplerSample.FourPoint

namespace Kepler.Sample
open Set Function Real

local notation "s8" => Flyspeck.sqrt8

/-- The closed conditions of a configuration with a fan. -/
def PolyCond (k : ℕ) (vv : ℕ → Space) : Prop :=
  periodic vv k ∧ (∀ i, vv i ∈ ballAnnulus) ∧
    (∀ i j, i % k ≠ j % k → 2 ≤ dist (vv i) (vv j)) ∧
    (∀ i, dist (vv i) (vv (i + 1)) ≤ 3.01) ∧
    ∀ i j, 0 ≤ triple (vv i) (vv (i + 1)) (vv j)

theorem continuous_triple_seq (i j l : ℕ) :
    Continuous fun vv : ℕ → Space => triple (vv i) (vv j) (vv l) := by
  simp only [triple_coord]
  fun_prop

theorem isClosed_polyCond (k : ℕ) : IsClosed {vv : ℕ → Space | PolyCond k vv} := by
  have h1 : IsClosed {vv : ℕ → Space | periodic vv k} := by
    unfold periodic
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) (continuous_apply _)
  have h2 : IsClosed {vv : ℕ → Space | ∀ i, vv i ∈ ballAnnulus} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_ballAnnulus.preimage (continuous_apply i)
  have hd : ∀ i j, Continuous fun vv : ℕ → Space => dist (vv i) (vv j) := fun i j =>
    (continuous_apply i).dist (continuous_apply j)
  have h3 : IsClosed {vv : ℕ → Space | ∀ i j, i % k ≠ j % k → 2 ≤ dist (vv i) (vv j)} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (hd i j)
  have h4 : IsClosed {vv : ℕ → Space | ∀ i, dist (vv i) (vv (i + 1)) ≤ 3.01} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (hd i (i + 1)) continuous_const
  have h5 : IsClosed {vv : ℕ → Space | ∀ i j, 0 ≤ triple (vv i) (vv (i + 1)) (vv j)} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_triple_seq i (i + 1) j)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-! ### Configurations -/

section seq
variable {vv : ℕ → Space} {k : ℕ}

theorem azimCycle_seq (hk : 3 ≤ k) (hper : periodic vv k)
    (hinj : ∀ i j, vv i = vv j → i % k = j % k)
    (hfan : FAN 0 (Scs.nodes vv) (Scs.edges vv)) (i : ℕ) :
    azimCycle (EE (vv i) (Scs.edges vv)) 0 (vv i) (vv (i + 1)) = vv (i + (k - 1)) := by
  have hE := EE_eq hk hper hinj i
  have hne := next_ne hk hinj i
  have hmem : vv (i + 1) ∈ EE (vv i) (Scs.edges vv) := by
    rw [hE]
    exact mem_insert _ _
  have hns : ¬ EE (vv i) (Scs.edges vv) ⊆ {vv (i + 1)} := by
    intro h
    have : vv (i + (k - 1)) ∈ EE (vv i) (Scs.edges vv) := by
      rw [hE]
      exact mem_insert_of_mem _ rfl
    exact hne (h this).symm
  obtain ⟨s1, s2, -⟩ := azimCycle_spec (fan_cyclicAt hfan (vv i)) hmem hns
  rcases hE.subset s2 with h | h
  · exact absurd h s1
  · exact h

/-- Every node is on the nonnegative side of every edge of a convex local fan. -/
theorem triple_nonneg_seq (hk : 3 ≤ k) (hper : periodic vv k)
    (hinj : ∀ i j, vv i = vv j → i % k = j % k)
    (hc : convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv)) (i j : ℕ) :
    0 ≤ triple (vv i) (vv (i + 1)) (vv j) := by
  have hfan : FAN 0 (Scs.nodes vv) (Scs.edges vv) := hc.1.1
  obtain ⟨hle, hw⟩ := hc.2 (vv i, vv (i + 1)) ⟨i, rfl⟩
  rw [azimInFan_eq hk hper hinj hfan i] at hle
  have hmem : vv j ∈ wedgeInFanGe (vv i, vv (i + 1)) (Scs.edges vv) := hw ⟨j, rfl⟩
  have hcard : 1 < (EE (vv i) (Scs.edges vv)).ncard := by
    rw [EE_eq hk hper hinj i, ncard_pair (next_ne hk hinj i)]
    norm_num
  have hmem' : vv j ∈ wedgeGe 0 (vv i) (vv (i + 1))
      (azimCycle (EE (vv i) (Scs.edges vv)) 0 (vv i) (vv (i + 1))) := by
    unfold wedgeInFanGe at hmem
    rwa [if_pos hcard] at hmem
  rw [azimCycle_seq hk hper hinj hfan i] at hmem'
  obtain ⟨m1, m2⟩ := hmem'
  obtain ⟨n1, -⟩ := seq_not_collinear hk hper hinj hfan i
  obtain ⟨c, hc0, -, hc⟩ := triple_eq_sin n1 (vv j)
  rw [hc]
  exact mul_nonneg hc0 (sin_nonneg_of_nonneg_of_le_pi m1 (m2.trans hle))

end seq

theorem polyCond_of_BBs {k : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ} (hk : 3 < k)
    (ha : ∀ i j, i % k ≠ j % k → 2 ≤ a i j) (hb : ∀ i, b i (i + 1) ≤ 3.01)
    {vv : ℕ → Space} (hvv : vv ∈ (mkUnadorned k d a b).BBs) : PolyCond k vv := by
  have hinj := BBs_inj (d := d) (b := b) (fun i j h => by linarith [ha i j h]) hvv
  have hd : ∀ i j, a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ b i j := hvv.2.2.1
  exact ⟨show periodic vv k from hvv.2.1, fun i => hvv.1 ⟨i, rfl⟩, fun i j h => (ha i j h).trans (hd i j).1,
    fun i => (hd i (i + 1)).2.trans (hb i),
    triple_nonneg_seq (k := k) (by omega) (show periodic vv k from hvv.2.1) hinj
      (BBs_convex hk hvv)⟩

/-- A sequence with the closed conditions is a convex local fan. -/
def Criterion : Prop :=
  ∀ (k : ℕ) (vv : ℕ → Space), 3 < k → PolyCond k vv →
    convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv)

theorem fanLimit_of_criterion (hC : Criterion) {k : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ} (hk : 3 < k)
    (ha : ∀ i j, i % k ≠ j % k → 2 ≤ a i j) (hb : ∀ i, b i (i + 1) ≤ 3.01) :
    (mkUnadorned k d a b).FanLimit := fun vv hvv =>
  hC k vv hk (closure_minimal (fun _ h => polyCond_of_BBs hk ha hb h) (isClosed_polyCond k) hvv)

/-! ### The initial systems -/

theorem csAdj_ge {k : ℕ} {a1 a2 : ℝ} (h1 : 2 ≤ a1) (h2 : 2 ≤ a2) {i j : ℕ}
    (h : i % k ≠ j % k) : 2 ≤ csAdj k a1 a2 i j := by
  unfold csAdj
  rw [if_neg h]
  split_ifs <;> assumption

theorem csAdj_succ {k : ℕ} (hk : 1 < k) (a1 a2 : ℝ) (i : ℕ) : csAdj k a1 a2 i (i + 1) = a1 := by
  unfold csAdj
  rw [if_neg (mod_shift_ne (by norm_num) hk), if_pos (Or.inl rfl)]

theorem two_h0_bounds : (2 : ℝ) ≤ 2 * h0 ∧ 2 * h0 ≤ 3.01 := by
  unfold h0
  constructor <;> norm_num

theorem sqrt8_bounds : (2 : ℝ) ≤ s8 ∧ s8 ≤ 3.01 := by
  unfold Flyspeck.sqrt8 Flyspeck.hsqrt
  rw [if_pos (by norm_num)]
  exact ⟨(Real.le_sqrt' (by norm_num)).2 (by norm_num),
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

theorem funlist_ge_5I3 {i j : ℕ} (h : i % 5 ≠ j % 5) :
    2 ≤ funlist [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0),
      ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5 i j := by
  have hh := two_h0_bounds.1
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

theorem funlist_le_5I3 (i : ℕ) :
    funlist [((0, 1), s8), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)]
      (2 * h0) 5 i (i + 1) ≤ 3.01 := by
  have hh := two_h0_bounds.2
  have h8 := sqrt8_bounds.2
  rw [funlist_mod, ← Nat.mod_add_mod i 5 1]
  have hr : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize i % 5 = r at hr ⊢
  interval_cases r <;>
    first
    | (simp [funlist, psort, assocD]; done)
    | (simp [funlist, psort, assocD]; linarith)

theorem funlist_ge_4I3 {i j : ℕ} (h : i % 4 ≠ j % 4) :
    2 ≤ funlist [((0, 1), 2 * h0), ((0, 2), s8), ((1, 3), s8)] 2 4 i j := by
  have hh := two_h0_bounds.1
  have h8 := sqrt8_bounds.1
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

theorem funlist_le_4I3 (i : ℕ) :
    funlist [((0, 1), s8), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) ≤ 3.01 := by
  have hh := two_h0_bounds.2
  have h8 := sqrt8_bounds.2
  rw [funlist_mod, ← Nat.mod_add_mod i 4 1]
  have hr : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize i % 4 = r at hr ⊢
  interval_cases r <;>
    first
    | (simp [funlist, psort, assocD]; done)
    | (simp [funlist, psort, assocD]; linarith)

/-- `XWITCCN`, from the criterion. -/
theorem XWITCCN_of_criterion (hC : Criterion) : XWITCCN_concl := by
  obtain ⟨hh1, hh2⟩ := two_h0_bounds
  obtain ⟨h81, h82⟩ := sqrt8_bounds
  refine XWITCCN_of_fanLimit fun s hs hk => ?_
  simp only [sInitList, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fanLimit_of_criterion hC (by norm_num) (fun i j h => csAdj_ge le_rfl hh1 h)
      fun i => by rw [csAdj_succ (by norm_num)]; exact hh2
  · exact fanLimit_of_criterion hC (by norm_num) (fun i j h => csAdj_ge le_rfl hh1 h)
      fun i => by rw [csAdj_succ (by norm_num)]; exact hh2
  · exact fanLimit_of_criterion hC (by norm_num) (fun i j h => csAdj_ge le_rfl hh1 h)
      fun i => by rw [csAdj_succ (by norm_num)]; exact hh2
  · exact absurd hk (by show ¬ (3 : ℕ) < 3; norm_num)
  · exact fanLimit_of_criterion hC (by norm_num) (fun i j h => csAdj_ge le_rfl h81 h)
      fun i => by rw [csAdj_succ (by norm_num)]; exact hh2
  · exact fanLimit_of_criterion hC (by norm_num)
      (fun i j h => csAdj_ge le_rfl (by norm_num) h)
      fun i => by rw [csAdj_succ (by norm_num)]; exact hh2
  · exact fanLimit_of_criterion hC (by norm_num) (fun i j h => funlist_ge_5I3 h)
      funlist_le_5I3
  · exact fanLimit_of_criterion hC (by norm_num) (fun i j h => funlist_ge_4I3 h)
      funlist_le_4I3

end Kepler.Sample
