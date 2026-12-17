/-
Sample port: the base of the reductions of the stable constraint systems (`scs_arrow_v39`).

* `Scs.Basic s` (`scs_basic_v39`): `s` is unadorned and has no marked edge.
* `mm_of_neg` (`SGTRNAF`, `UXCKFPE`): a basic system with a configuration of negative `taustar`
  has a minimizer.  For `3 < k` this is the closedness of the configurations (`criterion`) and
  the continuity of `taustar`; for `k = 3` the configurations are triangles.
* `tauK k vv`: the function `tau` of a configuration; `taustar_mk`: `taustar = tauK - d`.
* `arrow_of_cfg`: a reduction `scsArrow {s} S` holds if every configuration of `s` with negative
  `taustar` gives one of a basic system of `S`.  So the reductions that Flyspeck proves for the
  minimizers with their markings (`XWNHLMD`, `UAGHHBM`, ...) are statements about
  configurations here.
* `isScs_mk`: `IsScs` of an unadorned system from checks on the indices less than `k`;
  `periodic2_funlist`, `funlist_symm`, `periodic2_csAdj`, `csAdj_symm`, `periodic2_stab`,
  `stab_symm`.
* `BBs_bounds`: a configuration of a system is one of another system with the same `k` whose
  bounds hold for the indices less than `k`.
-/
import KeplerSample.HexTerminal

namespace Kepler.Sample
open Set Function Real

local notation "s8" => Flyspeck.sqrt8

/-! ### Periodic functions -/

theorem periodic2_mod {γ : Type*} {f : ℕ → ℕ → γ} {k : ℕ} (h : periodic2 f k) (i j : ℕ) :
    f i j = f (i % k) (j % k) := by
  have h1 : ∀ n i j, f (i + k * n) j = f i j := by
    intro n
    induction n with
    | zero => intro i j; simp
    | succ n ih =>
      intro i j
      rw [show i + k * (n + 1) = i + k * n + k by ring, (h _ _).1, ih]
  have h2 : ∀ n i j, f i (j + k * n) = f i j := by
    intro n
    induction n with
    | zero => intro i j; simp
    | succ n ih =>
      intro i j
      rw [show j + k * (n + 1) = j + k * n + k by ring, (h _ _).2, ih]
  conv_lhs => rw [← Nat.mod_add_div i k, ← Nat.mod_add_div j k]
  rw [h1, h2]

theorem periodic_mod {γ : Type*} {f : ℕ → γ} {k : ℕ} (h : periodic f k) (i : ℕ) :
    f i = f (i % k) := by
  have h1 : ∀ n i, f (i + k * n) = f i := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [show i + k * (n + 1) = i + k * n + k by ring, h, ih]
  conv_lhs => rw [← Nat.mod_add_div i k]
  rw [h1]

theorem periodic2_funlist (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k : ℕ) :
    periodic2 (funlist data d k) k := by
  intro i j
  constructor
  · rw [funlist_mod, Nat.add_mod_right, ← funlist_mod]
  · rw [funlist_mod data d k i (j + k), Nat.add_mod_right, ← funlist_mod]

theorem psort_symm (k i j : ℕ) : psort k (i, j) = psort k (j, i) := by
  unfold psort
  by_cases h1 : i % k ≤ j % k <;> by_cases h2 : j % k ≤ i % k
  · have : i % k = j % k := le_antisymm h1 h2
    simp [this]
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

theorem funlist_symm (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k i j : ℕ) :
    funlist data d k i j = funlist data d k j i := by
  unfold funlist
  rw [psort_symm k i j]
  have e1 : (j % k = i % k) ↔ (i % k = j % k) := eq_comm
  simp only [e1]

theorem periodic2_csAdj (k : ℕ) (a1 a2 : ℝ) : periodic2 (csAdj k a1 a2) k := by
  intro i j
  unfold csAdj
  constructor
  · rw [Nat.add_mod_right, show i + k + 1 = i + 1 + k by ring, Nat.add_mod_right]
  · rw [Nat.add_mod_right, show j + k + 1 = j + 1 + k by ring, Nat.add_mod_right]

theorem csAdj_symm (k : ℕ) (a1 a2 : ℝ) (i j : ℕ) : csAdj k a1 a2 i j = csAdj k a1 a2 j i := by
  unfold csAdj
  have e1 : (j % k = i % k) ↔ (i % k = j % k) := eq_comm
  have e2 : (i % k = (j + 1) % k ∨ (i + 1) % k = j % k) ↔
      (j % k = (i + 1) % k ∨ (j + 1) % k = i % k) :=
    ⟨fun h => h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩
  simp only [e1, e2]

theorem psort_mod (k i j : ℕ) : psort k (i, j) = psort k (i % k, j % k) := by
  unfold psort
  simp

/-- The upper bounds of `scsStabDiag`. -/
noncomputable def stabB (k : ℕ) (b : ℕ → ℕ → ℝ) (p q : ℕ) (i j : ℕ) : ℝ :=
  if psort k (p, q) = psort k (i, j) then cstab else b i j

theorem stab_eq (s : Scs) (p q : ℕ) :
    scsStabDiag s p q = mkUnadorned s.k s.d s.a (stabB s.k s.b p q) := rfl

theorem periodic2_stab {k : ℕ} {b : ℕ → ℕ → ℝ} (hb : periodic2 b k) (p q : ℕ) :
    periodic2 (stabB k b p q) k := by
  intro i j
  unfold stabB
  constructor
  · rw [psort_mod k (i + k) j, Nat.add_mod_right, ← psort_mod, (hb i j).1]
  · rw [psort_mod k i (j + k), Nat.add_mod_right, ← psort_mod, (hb i j).2]

theorem stab_symm {k : ℕ} {b : ℕ → ℕ → ℝ} (hb : ∀ i j, b i j = b j i) (p q i j : ℕ) :
    stabB k b p q i j = stabB k b p q j i := by
  unfold stabB
  rw [psort_symm k i j, hb i j]

/-! ### Basic systems -/

namespace Scs

/-- `scs_basic_v39 s`. -/
def Basic (s : Scs) : Prop := s.Unadorned ∧ s.J = fun _ _ => False

theorem basic_mk (k : ℕ) (d : ℝ) (a b : ℕ → ℕ → ℝ) : (mkUnadorned k d a b).Basic :=
  ⟨unadorned_mk k d a b, rfl⟩

theorem Basic.eq {s : Scs} (h : s.Basic) : s = mkUnadorned s.k s.d s.a s.b := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  cases s
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

end Scs

/-- The function `tau` of a configuration with `k` nodes. -/
noncomputable def tauK (k : ℕ) (vv : ℕ → Space) : ℝ :=
  if k ≤ 3 then tau3 (vv 0) (vv 1) (vv 2)
  else tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv)

theorem taustar_mk (k : ℕ) (d : ℝ) (a b : ℕ → ℕ → ℝ) (vv : ℕ → Space) :
    (mkUnadorned k d a b).taustar vv = tauK k vv - d := by
  unfold Scs.taustar tauK
  rw [dsv_unadorned]
  show (if k ≤ 3 then _ else _) = _
  split_ifs <;> rfl

theorem Scs.Basic.taustar {s : Scs} (h : s.Basic) (vv : ℕ → Space) :
    s.taustar vv = tauK s.k vv - s.d := by
  conv_lhs => rw [h.eq]
  exact taustar_mk _ _ _ _ _

/-! ### Triangles -/

theorem nc_swap {a b : Space} (h : ¬ Collinear ℝ {0, a, b}) : ¬ Collinear ℝ {0, b, a} := by
  rwa [Set.pair_comm]

theorem tau3_continuousAt {a b c : Space} (nab : ¬ Collinear ℝ {0, a, b})
    (nac : ¬ Collinear ℝ {0, a, c}) (nbc : ¬ Collinear ℝ {0, b, c}) :
    ContinuousAt (fun p : Space × Space × Space => tau3 p.1 p.2.1 p.2.2) (a, b, c) := by
  have hr := continuous_rho
  have s2 : Continuous fun p : Space × Space × Space => (p.2.1, p.2.2, p.1) :=
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
  have s3 : Continuous fun p : Space × Space × Space => (p.2.2, p.1, p.2.1) :=
    (continuous_snd.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have D1 : ContinuousAt (fun p : Space × Space × Space => dihV 0 p.1 p.2.1 p.2.2) (a, b, c) :=
    dihV_continuousAt (q := (a, b, c)) (projA_ne nab) (projA_ne nac)
  have D2 : ContinuousAt (fun p : Space × Space × Space => dihV 0 p.2.1 p.2.2 p.1) (a, b, c) :=
    ContinuousAt.comp (g := fun q : Space × Space × Space => dihV 0 q.1 q.2.1 q.2.2)
      (f := fun p : Space × Space × Space => (p.2.1, p.2.2, p.1)) (x := (a, b, c))
      (dihV_continuousAt (q := (b, c, a)) (projA_ne nbc) (projA_ne (nc_swap nab)))
      s2.continuousAt
  have D3 : ContinuousAt (fun p : Space × Space × Space => dihV 0 p.2.2 p.1 p.2.1) (a, b, c) :=
    ContinuousAt.comp (g := fun q : Space × Space × Space => dihV 0 q.1 q.2.1 q.2.2)
      (f := fun p : Space × Space × Space => (p.2.2, p.1, p.2.1)) (x := (a, b, c))
      (dihV_continuousAt (q := (c, a, b)) (projA_ne (nc_swap nac)) (projA_ne (nc_swap nbc)))
      s3.continuousAt
  have N1 : ContinuousAt (fun p : Space × Space × Space => Flyspeck.rho ‖p.1‖) (a, b, c) :=
    (hr.comp continuous_fst.norm).continuousAt
  have N2 : ContinuousAt (fun p : Space × Space × Space => Flyspeck.rho ‖p.2.1‖) (a, b, c) :=
    (hr.comp (continuous_fst.comp continuous_snd).norm).continuousAt
  have N3 : ContinuousAt (fun p : Space × Space × Space => Flyspeck.rho ‖p.2.2‖) (a, b, c) :=
    (hr.comp (continuous_snd.comp continuous_snd).norm).continuousAt
  unfold tau3
  exact (((N1.mul D1).add (N2.mul D2)).add (N3.mul D3)).sub continuousAt_const

theorem nodes_norm {vv : ℕ → Space} (hV : Scs.nodes vv ⊆ ballAnnulus) (i : ℕ) :
    2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25 := by
  have := annulus_norm (hV ⟨i, rfl⟩)
  exact ⟨this.1, by linarith [this.2]⟩

/-- The nodes of a configuration of a system of triangles are not on a line with the origin. -/
theorem tri_nc {s : Scs} (hs : s.IsScs) (hk : s.k = 3) {vv : ℕ → Space} (hvv : vv ∈ s.BBs) :
    ¬ Collinear ℝ {0, vv 0, vv 1} ∧ ¬ Collinear ℝ {0, vv 0, vv 2} ∧
      ¬ Collinear ℝ {0, vv 1, vv 2} := by
  obtain ⟨-, -, -, -, -, -, -, pa, -, -, pb, -, hsym, -, -, a2, b4, -⟩ := hs
  obtain ⟨hV, hper, hb, -⟩ := hvv
  have nb := nodes_norm hV
  have e02 : dist (vv 0) (vv 2) = dist (vv 2) (vv 3) := by
    have : vv 3 = vv 0 := by
      have := hper 0
      rw [hk] at this
      simpa using this
    rw [this, dist_comm]
  have b02 : dist (vv 0) (vv 2) < 4 := by
    rw [e02]
    exact lt_of_le_of_lt (hb 2 3).2 (b4 2 hk)
  exact ⟨annulus_nc (nb 0) (nb 1) ((a2 0 1 (by omega)).trans (hb 0 1).1)
      (lt_of_le_of_lt (hb 0 1).2 (b4 0 hk)),
    annulus_nc (nb 0) (nb 2) ((a2 0 2 (by omega)).trans (hb 0 2).1) b02,
    annulus_nc (nb 1) (nb 2) ((a2 1 2 (by omega)).trans (hb 1 2).1)
      (lt_of_le_of_lt (hb 1 2).2 (b4 1 hk))⟩

/-! ### Existence of a minimizer -/

theorem BBprime_of_neg {k : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ} (hs : (mkUnadorned k d a b).IsScs)
    {vv : ℕ → Space} (hvv : vv ∈ (mkUnadorned k d a b).BBs)
    (hneg : (mkUnadorned k d a b).taustar vv < 0) : (mkUnadorned k d a b).BBprime ≠ ∅ := by
  have hs' := hs
  obtain ⟨-, k3, -, -, -, -, -, pa, -, -, -, -, -, -, -, a2, -, bc, -⟩ := hs
  have pa' : periodic2 a k := pa
  have a2' : ∀ i j, i < k ∧ j < k ∧ i ≠ j → 2 ≤ a i j := a2
  have bc' : ∀ i, 3 < k → b i (i + 1) ≤ cstab := bc
  have k3' : 3 ≤ k := k3
  by_cases hk : 3 < k
  · have ha : ∀ i j, i % k ≠ j % k → 2 ≤ a i j := by
      intro i j h
      rw [periodic2_mod pa']
      exact a2' _ _ ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), h⟩
    have hb : ∀ i, b i (i + 1) ≤ 3.01 := fun i => by
      have := bc' i hk
      unfold cstab at this
      exact this
    exact Scs.BBprime_ne_empty (Scs.isClosed_BBs (fanLimit_of_criterion criterion hk ha hb))
      (taustar_continuousOn hk (fun i j h => by linarith [ha i j h])) hvv hneg
  · have e3 : k = 3 := by omega
    subst e3
    have hcl : IsClosed (mkUnadorned 3 d a b).BBs := by
      have e : (mkUnadorned 3 d a b).BBs = (mkUnadorned 3 d a b).BBs0 := by
        ext ww
        exact ⟨fun h => Scs.BBs_subset _ h, fun h =>
          ⟨by rintro _ ⟨i, rfl⟩; exact h.1 i, h.2.1, h.2.2, Or.inl le_rfl⟩⟩
      rw [e]
      exact Scs.isClosed_BBs0 _
    have hc : ContinuousOn (mkUnadorned 3 d a b).taustar (mkUnadorned 3 d a b).BBs := by
      have ef : (mkUnadorned 3 d a b).taustar =
          fun ww : ℕ → Space => tau3 (ww 0) (ww 1) (ww 2) - d := by
        funext ww
        rw [taustar_mk]
        unfold tauK
        simp
      rw [ef]
      intro ww hww
      apply ContinuousAt.continuousWithinAt
      obtain ⟨n1, n2, n3⟩ := tri_nc hs' rfl hww
      have c2 : Continuous fun ww : ℕ → Space => (ww 0, ww 1, ww 2) :=
        (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
      have c3 : ContinuousAt (fun ww : ℕ → Space => tau3 (ww 0) (ww 1) (ww 2)) ww :=
        ContinuousAt.comp (g := fun p : Space × Space × Space => tau3 p.1 p.2.1 p.2.2)
          (f := fun ww : ℕ → Space => (ww 0, ww 1, ww 2)) (x := ww)
          (tau3_continuousAt n1 n2 n3) c2.continuousAt
      exact c3.sub continuousAt_const
    exact Scs.BBprime_ne_empty hcl hc hvv hneg

/-- `SGTRNAF`: a basic system with a configuration of negative `taustar` has a minimizer. -/
theorem mm_of_neg {s : Scs} (hs : s.IsScs) (hB : s.Basic) {vv : ℕ → Space} (hvv : vv ∈ s.BBs)
    (hneg : s.taustar vv < 0) : s.MMs ≠ ∅ := by
  rw [unadorned_MMs hB.1]
  apply BBprime2_nonempty
  have e := hB.eq
  rw [e] at hs hvv hneg ⊢
  exact BBprime_of_neg hs hvv hneg

theorem neg_of_mm {s : Scs} (h : s.MMs ≠ ∅) : ∃ vv ∈ s.MMs, vv ∈ s.BBs ∧ s.taustar vv < 0 := by
  obtain ⟨vv, hvv⟩ := nonempty_iff_ne_empty.2 h
  exact ⟨vv, hvv, hvv.1.1.1, hvv.1.1.2.2⟩

/-- A reduction, from the minimizers of `s` to configurations of the systems of `S`. -/
theorem arrow_of_mm {s : Scs} {S : Set Scs} (h1 : ∀ t ∈ S, t.IsScs) (h2 : ∀ t ∈ S, t.Basic)
    (H : ∀ vv ∈ s.MMs, ∃ t ∈ S, ∃ ww ∈ t.BBs, t.taustar ww < 0) : scsArrow {s} S := by
  refine ⟨h1, ?_⟩
  by_cases h : s.MMs = ∅
  · left
    intro t ht
    rw [mem_singleton_iff.1 ht]
    exact h
  · right
    obtain ⟨vv, hvv, -, -⟩ := neg_of_mm h
    obtain ⟨t, ht, ww, hww, hneg⟩ := H vv hvv
    exact ⟨t, ht, mm_of_neg (h1 t ht) (h2 t ht) hww hneg⟩

/-- A reduction, from the configurations of `s` to configurations of the systems of `S`. -/
theorem arrow_of_cfg {s : Scs} {S : Set Scs} (h1 : ∀ t ∈ S, t.IsScs) (h2 : ∀ t ∈ S, t.Basic)
    (H : ∀ vv ∈ s.BBs, s.taustar vv < 0 → ∃ t ∈ S, ∃ ww ∈ t.BBs, t.taustar ww < 0) :
    scsArrow {s} S :=
  arrow_of_mm h1 h2 fun vv hvv => H vv hvv.1.1.1 hvv.1.1.2.2

/-! ### `IsScs` of an unadorned system -/

theorem isScs_mk {k : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ} (hk : 3 ≤ k) (hk6 : k ≤ 6) (hd : d < 0.9)
    (pa : periodic2 a k) (pb : periodic2 b k) (sa : ∀ i j, a i j = a j i)
    (sb : ∀ i j, b i j = b j i)
    (hab : ∀ i, i < k → ∀ j, j < k → a i j ≤ b i j)
    (a0 : ∀ i, i < k → a i i = 0)
    (a2 : ∀ i, i < k → ∀ j, j < k → i ≠ j → 2 ≤ a i j)
    (b4 : k = 3 → ∀ i, i < k → b i ((i + 1) % k) < 4)
    (bc : 3 < k → ∀ i, i < k → b i ((i + 1) % k) ≤ cstab)
    (F : Finset ℕ)
    (hF : ∀ i, i < k → (2 * h0 < b i ((i + 1) % k) ∨ 2 < a i ((i + 1) % k)) → i ∈ F)
    (hc : F.card + k ≤ 6) : (mkUnadorned k d a b).IsScs := by
  have k0 : 0 < k := by omega
  have ea : ∀ i, i < k → a i (i + 1) = a i ((i + 1) % k) := fun i hi => by
    rw [periodic2_mod pa i (i + 1), Nat.mod_eq_of_lt hi]
  have eb : ∀ i, i < k → b i (i + 1) = b i ((i + 1) % k) := fun i hi => by
    rw [periodic2_mod pb i (i + 1), Nat.mod_eq_of_lt hi]
  have eb' : ∀ i, b i (i + 1) = b (i % k) ((i % k + 1) % k) := fun i => by
    rw [periodic2_mod pb i (i + 1), Nat.mod_add_mod]
  refine ⟨hd, hk, hk6, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, pa, pa, pb, pb,
    fun _ _ => ⟨rfl, rfl⟩, fun i j => ⟨sa i j, sa i j, sb i j, sb i j, rfl⟩, ?_, ?_,
    fun i j h => a2 i h.1 j h.2.1 h.2.2, ?_, ?_, fun _ _ h => h.elim, fun _ _ h => h.elim, ?_⟩
  · intro i j
    refine ⟨le_rfl, ?_, le_rfl⟩
    show a i j ≤ b i j
    rw [periodic2_mod pa, periodic2_mod pb i j]
    exact hab _ (Nat.mod_lt _ k0) _ (Nat.mod_lt _ k0)
  · intro i
    show a i i = 0
    rw [periodic2_mod pa]
    exact a0 _ (Nat.mod_lt _ k0)
  · intro i h3
    show b i (i + 1) < 4
    rw [eb']
    exact b4 h3 _ (Nat.mod_lt _ k0)
  · intro i h3
    show b i (i + 1) ≤ cstab
    rw [eb']
    exact bc h3 _ (Nat.mod_lt _ k0)
  · show {i | i < k ∧ (2 * h0 < b i (i + 1) ∨ 2 < a i (i + 1))}.ncard + k ≤ 6
    have hsub : {i | i < k ∧ (2 * h0 < b i (i + 1) ∨ 2 < a i (i + 1))} ⊆ (F : Set ℕ) := by
      rintro i ⟨hi, h⟩
      rw [ea i hi, eb i hi] at h
      exact hF i hi h
    have := Set.ncard_le_ncard hsub F.finite_toSet
    rw [Set.ncard_coe_finset] at this
    omega

/-! ### Configurations of two systems with the same `k` -/

theorem BBs_bounds {k : ℕ} {d d' : ℝ} {a b a' b' : ℕ → ℕ → ℝ} (k0 : 0 < k) {vv : ℕ → Space}
    (hvv : vv ∈ (mkUnadorned k d a b).BBs) (pa : periodic2 a' k) (pb : periodic2 b' k)
    (H : ∀ i, i < k → ∀ j, j < k → a' i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ b' i j) :
    vv ∈ (mkUnadorned k d' a' b').BBs := by
  obtain ⟨hV, hper, -, hc⟩ := hvv
  have hper' : periodic vv k := hper
  refine ⟨hV, hper, ?_, hc⟩
  intro i j
  show a' i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ b' i j
  rw [periodic2_mod pa, periodic2_mod pb i j, periodic_mod hper' i, periodic_mod hper' j]
  exact H _ (Nat.mod_lt _ k0) _ (Nat.mod_lt _ k0)

theorem BBs_dist {k : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ} {vv : ℕ → Space}
    (hvv : vv ∈ (mkUnadorned k d a b).BBs) (i j : ℕ) :
    a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ b i j :=
  hvv.2.2.1 i j

end Kepler.Sample
