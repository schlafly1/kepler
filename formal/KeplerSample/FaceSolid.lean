/-
Sample port of Flyspeck's `PIIJBJK` (`fan/Conforming.hl`): a fully surrounded fan is conforming.
Last part: the solid angle of a face, and the theorem.

The cone of a face is cut by the planes through its first node and its other nodes into the
cones over the triangles of `FaceTri.lean` (`cone_mu`).  Each of them has the measure of Girard's
formula (`Girard.lean`), and the angles of the triangles at a node add up to the angle of the
dart at that node (`azim_add_triple`, `sum_tele`).

Flyspeck proves `PIIJBJK` by induction on the number of edges of the fan; the proof here goes
through the convexity of the faces instead.
-/
import KeplerSample.Girard

namespace Kepler.Sample
open Set Function Real MeasureTheory Metric

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

variable {V : Set Space} {E : Set (Set Space)}

/-! ### Angles -/

/-- Azimuth angles at an axis add up, for angles less than `π`. -/
theorem azim_add_triple {a b m c : Space} (h1 : 0 < triple a b m) (h2 : 0 < triple a m c)
    (h3 : 0 < triple a b c) : azim 0 a b m + azim 0 a m c = azim 0 a b c := by
  obtain ⟨W1, -, -⟩ := mu_wedge h1
  obtain ⟨W2, -, -⟩ := mu_wedge h2
  obtain ⟨W3, -, -⟩ := mu_wedge h3
  have hs := mu_split_tri {y | 0 < triple a b y ∧ 0 < triple a y c} (a := a) (b := m) (c := c)
    h2.ne'
  have e1 : {y | 0 < triple a b y ∧ 0 < triple a y c} ∩ {y | 0 < triple a m y} =
      {y | 0 < triple a m y ∧ 0 < triple a y c} := by
    ext y
    constructor
    · rintro ⟨⟨-, hc⟩, hm⟩
      exact ⟨hm, hc⟩
    · rintro ⟨hm, hc⟩
      have hm' : 0 < triple a m y := hm
      have hc' : 0 < triple a y c := hc
      have hp : 0 < triple a b y * triple a m c := by
        rw [plucker a b m y c]; exact add_pos (mul_pos h1 hc') (mul_pos h3 hm')
      exact ⟨⟨(pos_iff_pos_of_mul_pos hp).2 h2, hc⟩, hm⟩
  have e2 : {y | 0 < triple a b y ∧ 0 < triple a y c} ∩ {y | triple a m y < 0} =
      {y | 0 < triple a b y ∧ 0 < triple a y m} := by
    ext y
    constructor
    · rintro ⟨⟨hb, -⟩, hm⟩
      have hm' : triple a m y < 0 := hm
      refine ⟨hb, ?_⟩
      show 0 < triple a y m
      rw [triple_swap a m y]; exact neg_pos.2 hm'
    · rintro ⟨hb, hm⟩
      have hb' : 0 < triple a b y := hb
      have hm' : 0 < triple a y m := hm
      have hp : 0 < triple a b m * triple a y c := by
        rw [plucker a b y m c]; exact add_pos (mul_pos hb' h2) (mul_pos h3 hm')
      refine ⟨⟨hb, (pos_iff_pos_of_mul_pos hp).1 h1⟩, ?_⟩
      show triple a m y < 0
      rw [triple_swap a m y] at hm'; linarith
  rw [e1, e2, W3, W2, W1] at hs
  linarith

/-- The bookkeeping of the angles of the triangles of a face. -/
theorem sum_tele (α β g A D : ℕ → ℝ) (K : ℕ) (hA2 : A 2 = α 1)
    (hA : ∀ m, 2 ≤ m → m < K → A (m + 1) = A m + α m) (hD1 : D 1 = β 1)
    (hD : ∀ m, 2 ≤ m → m < K → D m = β m + g m) :
    ∀ m, 2 ≤ m → m ≤ K → ∑ j ∈ Finset.Ico 1 m, (α j + β j + g (j + 1) - π) =
      A m + ∑ j ∈ Finset.Ico 1 m, D j + g m - ((m : ℝ) - 1) * π := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    have e : Finset.Ico 1 2 = {1} := by
      ext x; rw [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [e, Finset.sum_singleton, Finset.sum_singleton, hA2, hD1]
    simp only [Nat.reduceAdd, Nat.cast_ofNat]
    ring
  | succ m hm ih =>
    intro hmK
    have := ih (by omega)
    rw [Finset.sum_Ico_succ_top (show 1 ≤ m by omega),
      Finset.sum_Ico_succ_top (show 1 ≤ m by omega), this, hA m hm (by omega),
      hD m hm (by omega)]
    push_cast
    ring

/-! ### The triangles of a face -/

theorem triple_smul_right (a b y : Space) (s : ℝ) : triple a b (s • y) = s * triple a b y := by
  tr

theorem triple_combo3 (a b x y z : Space) (s t u : ℝ) :
    triple a b (s • x + t • y + u • z) =
      s * triple a b x + t * triple a b y + u * triple a b z := by tr

/-- The cone over a triangle of nodes of a face is in the cone of the face. -/
theorem tri_subset_face (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) {v : ℕ → Space} {K : ℕ} (hC : FaceChain V E v K)
    (hpair : ∀ j, (ffOfHyp 0 V E)^[j] d0 = (v j, v (j + 1)))
    (hinj : ∀ i j, i ≤ K → j ≤ K → (ffOfHyp 0 V E)^[i] d0 = (ffOfHyp 0 V E)^[j] d0 → i = j)
    {j : ℕ} (h1 : 1 ≤ j) (hj : j < K) (hD : 0 < triple (v 0) (v j) (v (j + 1))) :
    tri (v 0) (v j) (v (j + 1)) ⊆ faceCone (orbitMap (ffOfHyp 0 V E) d0) := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  intro y hy p hp
  obtain ⟨c1, c2, c3⟩ := hy
  have hpd : p ∈ dartsOfHyp E V := by
    obtain ⟨n, -, rfl⟩ := hp
    rw [hpair n]; exact Or.inl (hC.dart n)
  have horb := orbitMap_eq_of_mem hfinD hperm hd0 hp
  have hmem : ∀ i, (v i, v (i + 1)) ∈ orbitMap (ffOfHyp 0 V E) p := fun i => by
    rw [horb]; exact ⟨i, Nat.zero_le _, (hpair i).symm⟩
  have hnn : ∀ i, 0 ≤ triple p.1 p.2 (v i) := fun i =>
    face_convex_le hfan hfs (r := p) (p := (v i, v (i + 1))) hpd (hmem i)
  have hst : ∀ i, (v i, v (i + 1)) ≠ p → (v i, v (i + 1)) ≠ ffOfHyp 0 V E p →
      0 < triple p.1 p.2 (v i) := fun i a b =>
    face_convex hfan hfs (p := p) (q := (v i, v (i + 1))) hpd (hmem i) a b
  have hne : ∀ i i', i ≤ K → i' ≤ K → (v i, v (i + 1)) = (v i', v (i' + 1)) → i = i' :=
    fun i i' hi hi' h => hinj i i' hi hi' (by rw [hpair i, hpair i']; exact h)
  have e : triple (v 0) (v j) (v (j + 1)) * triple p.1 p.2 y =
      triple (v j) (v (j + 1)) y * triple p.1 p.2 (v 0) +
        triple (v (j + 1)) (v 0) y * triple p.1 p.2 (v j) +
        triple (v 0) (v j) y * triple p.1 p.2 (v (j + 1)) := by
    rw [← triple_smul_right p.1 p.2 y (triple (v 0) (v j) (v (j + 1))), tri_expand,
      triple_combo3]
  have n0 := mul_nonneg c1.le (hnn 0)
  have n1 := mul_nonneg c2.le (hnn j)
  have n2 := mul_nonneg c3.le (hnn (j + 1))
  have hpos : 0 < triple (v 0) (v j) (v (j + 1)) * triple p.1 p.2 y := by
    rw [e]
    by_cases k0 : (v 0, v (0 + 1)) = p ∨ (v 0, v (0 + 1)) = ffOfHyp 0 V E p
    · by_cases k1 : (v j, v (j + 1)) = p ∨ (v j, v (j + 1)) = ffOfHyp 0 V E p
      · by_cases k2 : (v (j + 1), v (j + 1 + 1)) = p ∨
            (v (j + 1), v (j + 1 + 1)) = ffOfHyp 0 V E p
        · exact absurd trivial fun _ =>
            pigeon p (ffOfHyp 0 V E p) (v 0, v (0 + 1)) (v j, v (j + 1))
              (v (j + 1), v (j + 1 + 1))
              (fun e => by have := hne 0 j (by omega) (by omega) e; omega)
              (fun e => by have := hne 0 (j + 1) (by omega) (by omega) e; omega)
              (fun e => by have := hne j (j + 1) (by omega) (by omega) e; omega) k0 k1 k2
        · have s := mul_pos c3 (hst (j + 1) (fun e => k2 (Or.inl e)) (fun e => k2 (Or.inr e)))
          linarith
      · have s := mul_pos c2 (hst j (fun e => k1 (Or.inl e)) (fun e => k1 (Or.inr e)))
        linarith
    · have s := mul_pos c1 (hst 0 (fun e => k0 (Or.inl e)) (fun e => k0 (Or.inr e)))
      linarith
  exact (pos_iff_pos_of_mul_pos hpos).1 hD

/-- The measure of the cone of a face is the sum over its triangles. -/
theorem cone_mu {v : ℕ → Space} {K : ℕ} {F : Set Space}
    (Q1 : ∀ j, 1 ≤ j → j < K → 0 < triple (v 0) (v j) (v (j + 1)))
    (Q2 : ∀ j, 2 ≤ j → j ≤ K → 0 < triple (v 0) (v 1) (v j))
    (hTF : ∀ j, 1 ≤ j → j < K → tri (v 0) (v j) (v (j + 1)) ⊆ F)
    (hFj : ∀ y ∈ F, ∀ j, j ≤ K → 0 < triple (v j) (v (j + 1)) y) (hv1 : v (K + 1) = v 0)
    (hK : 1 ≤ K) : mu F = ∑ j ∈ Finset.Ico 1 K, mu (tri (v 0) (v j) (v (j + 1))) := by
  have main : ∀ m, 1 ≤ m → m ≤ K → mu F = ∑ j ∈ Finset.Ico 1 m, mu (tri (v 0) (v j) (v (j + 1))) +
      mu (F ∩ {y | 0 < triple (v 0) (v m) y}) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      have e : F ∩ {y | 0 < triple (v 0) (v 1) y} = F :=
        inter_eq_left.2 fun y hy => hFj y hy 0 (by omega)
      rw [Finset.Ico_self, Finset.sum_empty, zero_add, e]
    | succ m hm ih =>
      intro hmK
      have ihm := ih (by omega)
      have hm1 : m < K := by omega
      have hQ := Q1 m hm hm1
      have hs := mu_split_tri (F ∩ {y | 0 < triple (v 0) (v m) y}) (a := v 0) (b := v (m + 1))
        (c := v m) (by rw [triple_swap]; exact neg_ne_zero.2 hQ.ne')
      have e1 : F ∩ {y | 0 < triple (v 0) (v m) y} ∩ {y | 0 < triple (v 0) (v (m + 1)) y} =
          F ∩ {y | 0 < triple (v 0) (v (m + 1)) y} := by
        ext y
        constructor
        · rintro ⟨⟨hF, -⟩, h⟩
          exact ⟨hF, h⟩
        · rintro ⟨hF, h⟩
          refine ⟨⟨hF, ?_⟩, h⟩
          have h' : 0 < triple (v 0) (v (m + 1)) y := h
          have h0 : 0 < triple (v 0) (v 1) y := hFj y hF 0 (by omega)
          show 0 < triple (v 0) (v m) y
          rcases Nat.eq_or_lt_of_le hm with h1 | hm2
          · rw [← h1]; exact h0
          · have hp : 0 < triple (v 0) (v 1) (v (m + 1)) * triple (v 0) (v m) y := by
              rw [plucker (v 0) (v 1) (v m) (v (m + 1)) y]
              exact add_pos (mul_pos (Q2 m hm2 hm1.le) h') (mul_pos h0 hQ)
            exact (pos_iff_pos_of_mul_pos hp).1 (Q2 (m + 1) (by omega) hmK)
      have e2 : F ∩ {y | 0 < triple (v 0) (v m) y} ∩ {y | triple (v 0) (v (m + 1)) y < 0} =
          tri (v 0) (v m) (v (m + 1)) := by
        ext y
        constructor
        · rintro ⟨⟨hF, h1⟩, h2⟩
          have h2' : triple (v 0) (v (m + 1)) y < 0 := h2
          refine ⟨hFj y hF m hm1.le, ?_, h1⟩
          rw [show triple (v (m + 1)) (v 0) y = -triple (v 0) (v (m + 1)) y by tr]
          exact neg_pos.2 h2'
        · intro hy
          obtain ⟨c1, c2, c3⟩ := hy
          refine ⟨⟨hTF m hm hm1 ⟨c1, c2, c3⟩, c3⟩, ?_⟩
          show triple (v 0) (v (m + 1)) y < 0
          rw [show triple (v (m + 1)) (v 0) y = -triple (v 0) (v (m + 1)) y by tr] at c2
          linarith
      rw [e1, e2] at hs
      rw [Finset.sum_Ico_succ_top hm, ihm, hs]
      ring
  have e : F ∩ {y | 0 < triple (v 0) (v K) y} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨hF, h⟩
    have h' : 0 < triple (v 0) (v K) y := h
    have := hFj y hF K le_rfl
    rw [hv1, show triple (v K) (v 0) y = -triple (v 0) (v K) y by tr] at this
    linarith
  rw [main K hK le_rfl, e]
  simp [mu]

/-! ### The solid angle of a face -/

/-- The azimuth angle of a dart, from the dart before it in its face. -/
theorem dart_azim (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {a b c : Space}
    (hab : {a, b} ∈ E) (h : ffOfHyp 0 V E (a, b) = (b, c)) :
    azimDart V E (b, c) = azim 0 b c a := by
  obtain ⟨t, ht, htE, hcyc⟩ := ff_dart hfan hab
  have hct : c = t := by
    rw [h] at ht; exact (Prod.mk.inj ht).2
  subst hct
  have hd : (b, c) ∈ dartsOfHyp E V := Or.inl htE
  rw [(dart_facts hfan hfs hd).2.2.1, hcyc]

theorem conformingSolidAngle_of (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    conformingSolidAngle V E := by
  intro f hf
  rw [face_leads_eq hfan hfs hf]
  rw [faceSet_eq hfan] at hf
  obtain ⟨d0, hd0, rfl⟩ := hf
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  obtain ⟨v, K, hC, hpair, hper, hinj⟩ := exists_chain hfan hfs hd0
  have hK := chain_K hfan hC
  obtain ⟨Q1, Q2, -⟩ := chain_tri hfan hfs hC
  have Q1' : ∀ j, 1 ≤ j → j < K → 0 < triple (v 0) (v j) (v (j + 1)) :=
    fun j a b => (Q1 j a b).1
  have Q2' : ∀ j, 2 ≤ j → j ≤ K → 0 < triple (v 0) (v 1) (v j) := fun j a b => (Q2 j a b).1
  have hv1 : v (K + 1) = v 0 := by have := hC.per 0; rwa [zero_add] at this
  have hv2 : v (K + 2) = v 1 := by
    have := hC.per 1; rwa [show 1 + (K + 1) = K + 2 by omega] at this
  have hne : ∀ i i', i ≤ K → i' ≤ K → (v i, v (i + 1)) = (v i', v (i' + 1)) → i = i' :=
    fun i i' hi hi' h => hinj i i' hi hi' (by rw [hpair i, hpair i']; exact h)
  have hfin : (orbitMap (ffOfHyp 0 V E) d0).Finite := hfinD.subset (by
    rintro q ⟨n, -, rfl⟩
    rw [hpair n]; exact Or.inl (hC.dart n))
  obtain ⟨F, hF⟩ : ∃ F, F = faceCone (orbitMap (ffOfHyp 0 V E) d0) := ⟨_, rfl⟩
  rw [← hF]
  have hmeas : MeasurableSet F := by
    rw [hF, faceCone_eq]
    exact hfin.measurableSet_biInter fun p _ =>
      (isOpen_lt continuous_const (continuous_triple p.1 p.2)).measurableSet
  have hHM : ∀ r : ℝ, HolMeasurable (ball 0 r ∩ F) := fun r =>
    ⟨(measurableSet_ball.inter hmeas).nullMeasurableSet,
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne⟩
  have hrad : radial 1 0 (F ∩ ball 0 1) := by
    refine ⟨inter_subset_right, fun u hu t ht htu => ?_⟩
    rw [zero_add] at hu ⊢
    refine ⟨?_, ?_⟩
    · have hu1 := hu.1
      rw [hF] at hu1 ⊢
      intro p hp
      have h := hu1 p hp
      rw [show triple p.1 p.2 (t • u) = t * triple p.1 p.2 u by tr]
      exact mul_pos ht h
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
      exact htu
  refine ⟨hHM, ⟨1, one_pos, hrad⟩, ?_⟩
  have hsol := sol_spec (x := 0) (C := F) one_pos (by rw [inter_comm]; exact hHM 1) hrad
  have hmu : holVol (F ∩ ball 0 1) = mu F := rfl
  -- the darts of the face
  have hdart : ∀ j, azimDart V E (v (j + 1), v (j + 2)) = azim 0 (v (j + 1)) (v (j + 2)) (v j) :=
    fun j => by
      have := hpair (j + 1)
      rw [iterate_succ_apply', hpair j] at this
      exact dart_azim hfan hfs (hC.dart j) this
  have hsumf : ∑ᶠ p ∈ orbitMap (ffOfHyp 0 V E) d0, (azimDart V E p - π) =
      ∑ j ∈ Finset.range (K + 1), (azimDart V E (v j, v (j + 1)) - π) := by
    have himg : orbitMap (ffOfHyp 0 V E) d0 =
        (fun j => (v j, v (j + 1))) '' ↑(Finset.range (K + 1)) := by
      ext q
      constructor
      · rintro ⟨n, -, rfl⟩
        have hmod : (ffOfHyp 0 V E)^[n % (K + 1)] d0 = (ffOfHyp 0 V E)^[n] d0 :=
          (show IsPeriodicPt (ffOfHyp 0 V E) (K + 1) d0 from hper).iterate_mod_apply n
        refine ⟨n % (K + 1), ?_, ?_⟩
        · rw [Finset.coe_range, mem_Iio]; exact Nat.mod_lt _ (by omega)
        · show (v (n % (K + 1)), v (n % (K + 1) + 1)) = _
          rw [← hpair, hmod]
      · rintro ⟨j, -, rfl⟩
        exact ⟨j, Nat.zero_le _, (hpair j).symm⟩
    have hinjOn : InjOn (fun j => (v j, v (j + 1))) ↑(Finset.range (K + 1)) := by
      intro i hi j hj h
      rw [Finset.coe_range, mem_Iio] at hi hj
      exact hne i j (by omega) (by omega) h
    rw [himg, finsum_mem_image hinjOn, finsum_mem_coe_finset]
  -- the triangles
  have hTF : ∀ j, 1 ≤ j → j < K → tri (v 0) (v j) (v (j + 1)) ⊆ F := fun j h1 h2 => by
    rw [hF]; exact tri_subset_face hfan hfs hd0 hC hpair hinj h1 h2 (Q1' j h1 h2)
  have hFj : ∀ y ∈ F, ∀ j, j ≤ K → 0 < triple (v j) (v (j + 1)) y := fun y hy j _ => by
    rw [hF] at hy
    exact hy (v j, v (j + 1)) ⟨j, Nat.zero_le _, (hpair j).symm⟩
  have hmuF := cone_mu Q1' Q2' hTF hFj hv1 (by omega)
  have hg : ∀ j ∈ Finset.Ico 1 K, mu (tri (v 0) (v j) (v (j + 1))) =
      (azim 0 (v 0) (v j) (v (j + 1)) + azim 0 (v j) (v (j + 1)) (v 0) +
        azim 0 (v (j + 1)) (v 0) (v (j + 1 - 1)) - π) / 3 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Nat.add_sub_cancel]
    exact girard (Q1' j hj.1 hj.2)
  rw [Finset.sum_congr rfl hg, ← Finset.sum_div] at hmuF
  -- the angles
  have hA : ∀ m, 2 ≤ m → m < K → azim 0 (v 0) (v 1) (v (m + 1)) =
      azim 0 (v 0) (v 1) (v m) + azim 0 (v 0) (v m) (v (m + 1)) := fun m h1 h2 =>
    (azim_add_triple (Q2' m h1 h2.le) (Q1' m (by omega) h2) (Q2' (m + 1) (by omega) h2)).symm
  have hD1 : azimDart V E (v 1, v (1 + 1)) = azim 0 (v 1) (v (1 + 1)) (v 0) := hdart 0
  have hD : ∀ m, 2 ≤ m → m < K → azimDart V E (v m, v (m + 1)) =
      azim 0 (v m) (v (m + 1)) (v 0) + azim 0 (v m) (v 0) (v (m - 1)) := by
    intro m h1 h2
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hd := hdart i
    have ha := azim_add_triple (a := v (i + 1)) (b := v (i + 2)) (m := v 0) (c := v i)
      (by rw [← triple_rot]; exact Q1' (i + 1) (by omega) h2)
      (by rw [triple_rot]; exact Q1' i (by omega) (by omega)) (hC.conv i)
    exact hd.trans ha.symm
  have htele : ∑ j ∈ Finset.Ico 1 K, (azim 0 (v 0) (v j) (v (j + 1)) +
      azim 0 (v j) (v (j + 1)) (v 0) + azim 0 (v (j + 1)) (v 0) (v (j + 1 - 1)) - π) =
      azim 0 (v 0) (v 1) (v K) + ∑ j ∈ Finset.Ico 1 K, azimDart V E (v j, v (j + 1)) +
        azim 0 (v K) (v 0) (v (K - 1)) - ((K : ℝ) - 1) * π :=
    sum_tele (fun j => azim 0 (v 0) (v j) (v (j + 1))) (fun j => azim 0 (v j) (v (j + 1)) (v 0))
      (fun m => azim 0 (v m) (v 0) (v (m - 1))) (fun m => azim 0 (v 0) (v 1) (v m))
      (fun j => azimDart V E (v j, v (j + 1))) K rfl hA hD1 hD K hK le_rfl
  have hgK : azim 0 (v K) (v 0) (v (K - 1)) = azimDart V E (v K, v (K + 1)) := by
    obtain ⟨i, hi⟩ : ∃ i, K = i + 1 := ⟨K - 1, by omega⟩
    have hd := hdart i
    rw [hi, Nat.add_sub_cancel]
    rw [show v (i + 2) = v 0 by rw [← hv1, hi]] at hd
    rw [show v (i + 1 + 1) = v 0 by rw [← hv1, hi]]
    exact hd.symm
  have hA0 : azim 0 (v 0) (v 1) (v K) = azimDart V E (v 0, v (0 + 1)) := by
    have hd := hdart K
    rw [hv1, hv2] at hd
    exact hd.symm
  have hsum : ∀ A : ℕ → ℝ, ∑ j ∈ Finset.range (K + 1), A j =
      A 0 + ∑ j ∈ Finset.Ico 1 K, A j + A K := by
    intro A
    rw [Finset.sum_range_succ, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (show 0 < K by omega)]
  have h1 : ∑ j ∈ Finset.range (K + 1), azimDart V E (v j, v (j + 1)) =
      azimDart V E (v 0, v (0 + 1)) + ∑ j ∈ Finset.Ico 1 K, azimDart V E (v j, v (j + 1)) +
        azimDart V E (v K, v (K + 1)) := hsum _
  rw [hsol, hmu, hsumf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, hmuF, htele, h1, hgK, hA0]
  push_cast
  ring

/-! ### The theorem -/

/-- `PIIJBJK`: a fully surrounded fan is conforming. -/
theorem PIIJBJK (hfan : FAN 0 V E) (hfs : fullySurrounded V E) : conforming V E :=
  ⟨hfs, conformingBijection_of hfan hfs, conformingHalfSpace_of hfan hfs,
    conformingSolidAngle_of hfan hfs, conformingDiagonal_of hfan hfs⟩

/-- The standard fan of a contravening packing is conforming. -/
theorem contravening_conforming (h : contravening V) : conforming V (ESTD V) :=
  contravening_conforming_of h PIIJBJK

/-- `JGTDEBU1`: the hypermap of the standard fan of a contravening packing is planar. -/
theorem contravening_planar (h : contravening V) : (hypermapOfFan V (ESTD V)).Planar :=
  contravening_planar_of h PIIJBJK

end Kepler.Sample
