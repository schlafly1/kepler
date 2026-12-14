/-
Sample port: `HYP (x,V,E)` of a fan is a hypermap (Flyspeck `HYP_LEMMA` and
`ELMS_OF_HYPERMAP_HYP`, `local/WRGCVDR.hl` lines 1966–1996, which rest on the fan chapter and on
the theory of `azim_cycle` in HOL Light's `Multivariate/flyspeck.ml`).

The proof here is direct.  In a fan, two edges at a node `v` are in different half-planes of the
axis through `x` and `v` (`fan_azim_eq_zero`, from the intersection property `fan7`).  From that
and the additivity of `azim`, the map `azim_cycle` is a permutation of the neighbours of `v`
(`azimCycle_bijOn`), and the identities between the three maps of `HYP` follow.
-/
import KeplerSample.LocalFan

namespace Kepler.Sample
open Set Function Real

/-! ### More about `azim` -/

theorem azim_self {x v p : Space} (hp : ¬ Collinear ℝ {x, v, p}) : azim x v p p = 0 := by
  have h2 := azim_lt x v p p
  rcases azim_add hp hp hp with h | h <;> linarith

theorem azim_eq_zero_of_eq {x v p q q' : Space} (hp : ¬ Collinear ℝ {x, v, p})
    (hq : ¬ Collinear ℝ {x, v, q}) (hq' : ¬ Collinear ℝ {x, v, q'})
    (h : azim x v p q = azim x v p q') : azim x v q q' = 0 := by
  have h2 := azim_lt x v q q'
  rcases azim_add hp hq hq' with h' | h' <;> linarith

theorem azim_add_swap {x v p p' : Space} (hp : ¬ Collinear ℝ {x, v, p})
    (hp' : ¬ Collinear ℝ {x, v, p'}) (h : azim x v p p' ≠ 0) :
    azim x v p p' + azim x v p' p = 2 * π := by
  have n1 := azim_nonneg x v p p'
  have n2 := azim_nonneg x v p' p
  rcases azim_add hp hp' hp with h' | h'
  · rw [azim_self hp] at h'
    exact absurd (by linarith) h
  · rw [azim_self hp] at h'; linarith

/-! ### `azim_cycle` is a permutation -/

/-- A finite set of points off the axis through `x` and `v`, no two in the same half-plane. -/
def CyclicAt (x v : Space) (W : Set Space) : Prop :=
  W.Finite ∧ (∀ p ∈ W, ¬ Collinear ℝ {x, v, p}) ∧ ∀ p ∈ W, ∀ q ∈ W, azim x v p q = 0 → p = q

theorem azimCycle_of_subset {W : Set Space} {x v p : Space} (h : W ⊆ {p}) :
    azimCycle W x v p = p := by
  unfold azimCycle; simp only [h, ↓reduceIte]

/-- The point after `p` is another point of `W`, with the least angle from `p`. -/
theorem azimCycle_spec {W : Set Space} {x v p : Space} (hW : CyclicAt x v W) (hp : p ∈ W)
    (h : ¬ W ⊆ {p}) :
    azimCycle W x v p ≠ p ∧ azimCycle W x v p ∈ W ∧
      ∀ q ∈ W, q ≠ p → azim x v p (azimCycle W x v p) ≤ azim x v p q := by
  obtain ⟨hfin, hcol, hinj⟩ := hW
  have hex : ∃ u, u ≠ p ∧ u ∈ W ∧ ∀ q, q ≠ p ∧ q ∈ W →
      azim x v p u < azim x v p q ∨
        (azim x v p u = azim x v p q ∧
          ‖projection (v - x) (u - x)‖ ≤ ‖projection (v - x) (q - x)‖) := by
    obtain ⟨z, hzW, hz⟩ := Set.not_subset.1 h
    obtain ⟨u, hu, hmin⟩ := Set.exists_min_image (W \ {p}) (azim x v p)
      (hfin.subset diff_subset) ⟨z, hzW, hz⟩
    refine ⟨u, hu.2, hu.1, ?_⟩
    rintro q ⟨hqp, hqW⟩
    rcases lt_or_eq_of_le (hmin q ⟨hqW, hqp⟩) with hlt | heq
    · exact Or.inl hlt
    · have := hinj u hu.1 q hqW (azim_eq_zero_of_eq (hcol p hp) (hcol u hu.1) (hcol q hqW) heq)
      subst this
      exact Or.inr ⟨rfl, le_rfl⟩
  have hs := Classical.epsilon_spec hex
  unfold azimCycle
  simp only [h, ↓reduceIte]
  refine ⟨hs.1, hs.2.1, fun q hqW hqp => ?_⟩
  rcases hs.2.2 q ⟨hqp, hqW⟩ with hlt | heq
  · exact hlt.le
  · exact heq.1.le

theorem azimCycle_bijOn {W : Set Space} {x v : Space} (hW : CyclicAt x v W) :
    BijOn (azimCycle W x v) W W := by
  have hmaps : MapsTo (azimCycle W x v) W W := by
    intro p hp
    by_cases h : W ⊆ {p}
    · rw [azimCycle_of_subset h]; exact hp
    · exact (azimCycle_spec hW hp h).2.1
  rw [← hW.1.injOn_iff_bijOn_of_mapsTo hmaps]
  intro p hp p' hp' he
  by_contra hne
  have hnp : ¬ W ⊆ {p} := fun h => hne (h hp').symm
  have hnp' : ¬ W ⊆ {p'} := fun h => hne (h hp)
  obtain ⟨hu, huW, hmin⟩ := azimCycle_spec hW hp hnp
  obtain ⟨hu', -, hmin'⟩ := azimCycle_spec hW hp' hnp'
  rw [← he] at hu' hmin'
  set u := azimCycle W x v p
  obtain ⟨-, hcol, hinj⟩ := hW
  have cp := hcol p hp
  have cp' := hcol p' hp'
  have cu := hcol u huW
  have hA : azim x v p p' ≠ 0 := fun h => hne (hinj p hp p' hp' h)
  have hA' : azim x v p' p ≠ 0 := fun h => hne (hinj p' hp' p hp h).symm
  have hU : azim x v p u < azim x v p p' := by
    refine lt_of_le_of_ne (hmin p' hp' (Ne.symm hne)) fun h => ?_
    exact hu' (hinj u huW p' hp' (azim_eq_zero_of_eq cp cu cp' h))
  have hU' : azim x v p' u < azim x v p' p := by
    refine lt_of_le_of_ne (hmin' p hp hne) fun h => ?_
    exact hu (hinj u huW p hp (azim_eq_zero_of_eq cp' cu cp h))
  have hsum := azim_add_swap cp cp' hA
  have n1 := azim_nonneg x v p' u
  have n2 := azim_nonneg x v p u
  rcases azim_add cp cp' cu with h | h <;> linarith

/-! ### Cones over one and two points -/

theorem mem_affGe_1_1 {x a p : Space} (hxa : x ≠ a) (hp : p ∈ affGe {x} {a}) :
    ∃ s1 s2 : ℝ, 0 ≤ s2 ∧ s1 + s2 = 1 ∧ p = s1 • x + s2 • a := by
  obtain ⟨f, rfl, hs, h1⟩ := hp
  have hu : ({x} ∪ {a} : Set Space) = {x, a} := singleton_union
  rw [hu, finsum_mem_pair hxa] at h1
  rw [hu, finsum_mem_pair hxa]
  exact ⟨f x, f a, hs a rfl, h1, rfl⟩

theorem mem_affGe_1_2_of {x a b : Space} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    {t1 t2 t3 : ℝ} (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (h : t1 + t2 + t3 = 1) :
    t1 • x + t2 • a + t3 • b ∈ affGe {x} {a, b} := by
  classical
  have hx : x ∉ ({a, b} : Set Space) := by simp [hxa, hxb]
  refine ⟨fun y => if y = x then t1 else if y = a then t2 else t3, ?_, ?_, ?_⟩
  · rw [singleton_union, finsum_mem_insert _ hx (toFinite _), finsum_mem_pair hab]
    simp [Ne.symm hxa, Ne.symm hxb, Ne.symm hab, add_assoc]
  · intro y hy
    rcases hy with hy | hy
    · simp [hy, Ne.symm hxa, h2]
    · have hy' : y = b := hy
      simp [hy', Ne.symm hxb, Ne.symm hab, h3]
  · rw [singleton_union, finsum_mem_insert _ hx (toFinite _), finsum_mem_pair hab]
    simp [Ne.symm hxa, Ne.symm hxb, Ne.symm hab]
    linarith

/-! ### The edges at a node of a fan -/

theorem graph_pair_ne {E : Set (Set Space)} (hg : graph E) {v p : Space} (h : {v, p} ∈ E) :
    v ≠ p := by
  rintro rfl
  have := (hg {v, v} h).2
  rw [pair_eq_singleton, ncard_singleton] at this
  norm_num at this

theorem ne_of_not_collinear' {x v p : Space} (h : ¬ Collinear ℝ {x, v, p}) : x ≠ p := by
  rintro rfl
  apply h
  have : ({x, v, x} : Set Space) = {x, v} := by
    ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  rw [this]; exact collinear_pair ℝ _ _

/-- In a fan, two edges at `v` are not in the same half-plane of the axis through `x` and `v`. -/
theorem fan_azim_eq_zero {x : Space} {V : Set Space} {E : Set (Set Space)} (hfan : FAN x V E)
    {v p q : Space} (hp : p ∈ EE v E) (hq : q ∈ EE v E) (h0 : azim x v p q = 0) : p = q := by
  obtain ⟨-, hgraph, -, -, h6, h7⟩ := hfan
  by_contra hpq
  have cp : ¬ Collinear ℝ {x, v, p} := by
    have := h6 {v, p} hp; rwa [singleton_union] at this
  have cq : ¬ Collinear ℝ {x, v, q} := by
    have := h6 {v, q} hq; rwa [singleton_union] at this
  have hxv : x ≠ v := (ne_of_not_collinear cp).symm
  have hvp : v ≠ p := graph_pair_ne hgraph hp
  have hvq : v ≠ q := graph_pair_ne hgraph hq
  have hxp : x ≠ p := ne_of_not_collinear' cp
  have hxq : x ≠ q := ne_of_not_collinear' cq
  obtain ⟨ρ, h, hρ, e⟩ := azim_eq_zero_imp cp cq h0
  have hint : ({v, p} ∩ {v, q} : Set Space) = {v} := by
    ext z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact h1
      · exact h1
      · exact h2
      · exact absurd (h1.symm.trans h2) hpq
    · intro hz; exact ⟨Or.inl hz, Or.inl hz⟩
  have h7' := h7 {v, p} {v, q} (Or.inl hp) (Or.inl hq)
  rw [hint] at h7'
  rcases le_or_gt 0 h with hh | hh
  · have m1 : q ∈ affGe {x} {v, p} := by
      have e1 : q = (1 - ρ - h) • x + h • v + ρ • p := by
        have : q = x + (ρ • (p - x) + h • (v - x)) := by rw [← e]; abel
        rw [this]; module
      rw [e1]; exact mem_affGe_1_2_of hxv hxp hvp hh hρ.le (by ring)
    have m2 : q ∈ affGe {x} {v, q} := by
      have := mem_affGe_1_2_of hxv hxq hvq (t1 := 0) (t2 := 0) (t3 := 1) le_rfl zero_le_one
        (by norm_num)
      simpa using this
    have m3 : q ∈ affGe {x} {v} := by rw [← h7']; exact ⟨m1, m2⟩
    obtain ⟨s1, s2, -, hs, eq⟩ := mem_affGe_1_1 hxv m3
    apply cq
    refine collinear_of_sub_eq_smul (c := s2) ?_
    have hs1 : s1 = 1 - s2 := by linarith
    rw [eq, hs1]; module
  · have m1 : x + ρ • (p - x) ∈ affGe {x} {v, p} := by
      have e1 : x + ρ • (p - x) = (1 - ρ) • x + (0 : ℝ) • v + ρ • p := by module
      rw [e1]; exact mem_affGe_1_2_of hxv hxp hvp le_rfl hρ.le (by ring)
    have m2 : x + ρ • (p - x) ∈ affGe {x} {v, q} := by
      have e2 : x + ρ • (p - x) = h • x + (-h) • v + (1 : ℝ) • q := by
        have : ρ • (p - x) = (q - x) - h • (v - x) := by rw [e]; abel
        rw [this]; module
      rw [e2]; exact mem_affGe_1_2_of hxv hxq hvq (by linarith) zero_le_one (by ring)
    have m3 : x + ρ • (p - x) ∈ affGe {x} {v} := by rw [← h7']; exact ⟨m1, m2⟩
    obtain ⟨s1, s2, -, hs, eq⟩ := mem_affGe_1_1 hxv m3
    apply cp
    refine collinear_of_sub_eq_smul (c := ρ⁻¹ * s2) ?_
    have hs1 : s1 = 1 - s2 := by linarith
    have e3 : ρ • (p - x) = s2 • (v - x) := by
      calc ρ • (p - x) = (x + ρ • (p - x)) - x := by abel
        _ = s2 • (v - x) := by rw [eq, hs1]; module
    rw [mul_smul, ← e3, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]

theorem fan_cyclicAt {x : Space} {V : Set Space} {E : Set (Set Space)} (hfan : FAN x V E)
    (v : Space) : CyclicAt x v (EE v E) := by
  refine ⟨?_, ?_, fun p hp q hq h => fan_azim_eq_zero hfan hp hq h⟩
  · refine hfan.2.2.1.1.subset fun w hw => hfan.1 ?_
    exact ⟨{v, w}, hw, by simp⟩
  · intro p hp
    have := hfan.2.2.2.2.1 {v, p} hp
    rwa [singleton_union] at this

/-- `BIJ_AZIM_CYCLE_EE`. -/
theorem BIJ_AZIM_CYCLE_EE {x : Space} {V : Set Space} {E : Set (Set Space)} (hfan : FAN x V E)
    (v : Space) : BijOn (azimCycle (EE v E) x v) (EE v E) (EE v E) :=
  azimCycle_bijOn (fan_cyclicAt hfan v)

/-! ### The three maps -/

section
variable {x : Space} {V : Set Space} {E : Set (Set Space)}

theorem ee_ee (d : Space × Space) : eeOfHyp x V E (eeOfHyp x V E d) = d := by
  obtain ⟨v, u⟩ := d
  by_cases hd : (v, u) ∈ dartsOfHyp E V
  · have hd' : (u, v) ∈ dartsOfHyp E V := by
      rcases hd with ho | ⟨h1, h2, h3⟩
      · left; show {u, v} ∈ E; rw [pair_comm]; exact ho
      · have h1' : v = u := h1
        subst h1'; exact Or.inr ⟨rfl, h2, h3⟩
    simp [eeOfHyp, hd, hd']
  · simp [eeOfHyp, hd]

/-- The spelled-out value of `ff_of_hyp` at an ordered pair of `E`. -/
theorem ff_ord {v u : Space} (ho : {v, u} ∈ E) :
    ffOfHyp x V E (v, u) =
      (u, Classical.epsilon fun y => y ∈ EE u E ∧ azimCycle (EE u E) x u y = v) := by
  have hd : (v, u) ∈ dartsOfHyp E V := Or.inl ho
  have hvu : v ∈ EE u E := by show {u, v} ∈ E; rw [pair_comm]; exact ho
  have hne : EE u E ≠ ∅ := Set.Nonempty.ne_empty ⟨v, hvu⟩
  unfold ffOfHyp ivsAzimCycle
  simp only [hd, hne, ↓reduceIte]

theorem nn_ff (hfan : FAN x V E) (d : Space × Space) :
    nnOfHyp x V E (ffOfHyp x V E d) = eeOfHyp x V E d := by
  obtain ⟨v, u⟩ := d
  by_cases hd : (v, u) ∈ dartsOfHyp E V
  · rcases hd with ho | ⟨h1, h2, h3⟩
    · have hd : (v, u) ∈ dartsOfHyp E V := Or.inl ho
      have hvu : v ∈ EE u E := by show {u, v} ∈ E; rw [pair_comm]; exact ho
      obtain ⟨y, hy, hyv⟩ := (BIJ_AZIM_CYCLE_EE hfan u).surjOn hvu
      have hs := Classical.epsilon_spec
        (p := fun y => y ∈ EE u E ∧ azimCycle (EE u E) x u y = v) ⟨y, hy, hyv⟩
      have hd2 : (u, Classical.epsilon fun y => y ∈ EE u E ∧ azimCycle (EE u E) x u y = v) ∈
          dartsOfHyp E V := Or.inl hs.1
      rw [ff_ord ho]
      unfold nnOfHyp eeOfHyp
      simp only [hd, hd2, ↓reduceIte]
      rw [hs.2]
    · have h1' : v = u := h1
      subst h1'
      have hd : (v, v) ∈ dartsOfHyp E V := Or.inr ⟨rfl, h2, h3⟩
      have h3' : EE v E = ∅ := h3
      simp [ffOfHyp, nnOfHyp, eeOfHyp, ivsAzimCycle, hd, h3', azimCycle_of_subset]
  · simp [ffOfHyp, nnOfHyp, eeOfHyp, hd]

theorem ff_ee_nn (hfan : FAN x V E) (d : Space × Space) :
    ffOfHyp x V E (eeOfHyp x V E (nnOfHyp x V E d)) = d := by
  obtain ⟨v, u⟩ := d
  by_cases hd : (v, u) ∈ dartsOfHyp E V
  · rcases hd with ho | ⟨h1, h2, h3⟩
    · have hd : (v, u) ∈ dartsOfHyp E V := Or.inl ho
      have hb := BIJ_AZIM_CYCLE_EE hfan v
      have hu : u ∈ EE v E := ho
      have hsW : azimCycle (EE v E) x v u ∈ EE v E := hb.mapsTo hu
      have hd1 : (v, azimCycle (EE v E) x v u) ∈ dartsOfHyp E V := Or.inl hsW
      have ho2 : {azimCycle (EE v E) x v u, v} ∈ E := by rw [pair_comm]; exact hsW
      have hd2 : (azimCycle (EE v E) x v u, v) ∈ dartsOfHyp E V := Or.inl ho2
      have hs := Classical.epsilon_spec
        (p := fun y => y ∈ EE v E ∧ azimCycle (EE v E) x v y = azimCycle (EE v E) x v u)
        ⟨u, hu, rfl⟩
      have hn : nnOfHyp x V E (v, u) = (v, azimCycle (EE v E) x v u) := by
        unfold nnOfHyp; simp only [hd, ↓reduceIte]
      have he : eeOfHyp x V E (v, azimCycle (EE v E) x v u) = (azimCycle (EE v E) x v u, v) := by
        unfold eeOfHyp; simp only [hd1, ↓reduceIte]
      rw [hn, he, ff_ord ho2, hb.injOn hs.1 hu hs.2]
    · have h1' : v = u := h1
      subst h1'
      have hd : (v, v) ∈ dartsOfHyp E V := Or.inr ⟨rfl, h2, h3⟩
      have h3' : EE v E = ∅ := h3
      simp [ffOfHyp, nnOfHyp, eeOfHyp, ivsAzimCycle, hd, h3', azimCycle_of_subset]
  · simp [ffOfHyp, nnOfHyp, eeOfHyp, hd]

theorem finite_dartsOfHyp (hfan : FAN x V E) : (dartsOfHyp E V).Finite := by
  have hV : V.Finite := hfan.2.2.1.1
  refine (hV.prod hV).subset ?_
  rintro ⟨v, u⟩ (ho | ⟨h1, h2, -⟩)
  · exact ⟨hfan.1 ⟨{v, u}, ho, by simp⟩, hfan.1 ⟨{v, u}, ho, by simp⟩⟩
  · have h1' : v = u := h1
    subst h1'; exact ⟨h2, h2⟩

/-- The tuple `HYP (x,V,E)` of a fan is a hypermap. -/
theorem HYP_is_hypermap (hfan : FAN x V E) :
    (dartsOfHyp E V).Finite ∧ Permutes (eeOfHyp x V E) (dartsOfHyp E V) ∧
      Permutes (nnOfHyp x V E) (dartsOfHyp E V) ∧ Permutes (ffOfHyp x V E) (dartsOfHyp E V) ∧
      eeOfHyp x V E ∘ nnOfHyp x V E ∘ ffOfHyp x V E = id := by
  have h1 : ∀ d, eeOfHyp x V E (nnOfHyp x V E (ffOfHyp x V E d)) = d := fun d => by
    rw [nn_ff hfan, ee_ee]
  have h2 : ∀ d, nnOfHyp x V E (ffOfHyp x V E (eeOfHyp x V E d)) = d := fun d => by
    rw [nn_ff hfan, ee_ee]
  refine ⟨finite_dartsOfHyp hfan, ⟨fun d hd => ?_, ?_⟩, ⟨fun d hd => ?_, ?_⟩,
    ⟨fun d hd => ?_, ?_⟩, funext h1⟩
  · simp [eeOfHyp, hd]
  · exact bijective_iff_has_inverse.2 ⟨eeOfHyp x V E, ee_ee, ee_ee⟩
  · simp [nnOfHyp, hd]
  · exact bijective_iff_has_inverse.2
      ⟨ffOfHyp x V E ∘ eeOfHyp x V E, ff_ee_nn hfan, h2⟩
  · simp [ffOfHyp, hd]
  · exact bijective_iff_has_inverse.2
      ⟨eeOfHyp x V E ∘ nnOfHyp x V E, h1, ff_ee_nn hfan⟩

/-- `HYP_LEMMA` and `ELMS_OF_HYPERMAP_HYP`: the parts of the hypermap of a fan. -/
theorem ELMS_OF_HYPERMAP_HYP (hfan : FAN x V E) :
    (hypermapOf (HYP x V E)).dart = dartsOfHyp E V ∧
      (hypermapOf (HYP x V E)).edgeMap = eeOfHyp x V E ∧
      (hypermapOf (HYP x V E)).nodeMap = nnOfHyp x V E ∧
      (hypermapOf (HYP x V E)).faceMap = ffOfHyp x V E := by
  have h := HYP_is_hypermap hfan
  unfold hypermapOf
  rw [dif_pos (by exact h)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `PLAIN_HYPERMAP_OF_FAN` (`fan/hypermap_and_fan.hl` line 1360), for the hypermap `HYP`:
the hypermap of a fan is plain. -/
theorem PLAIN_HYPERMAP_OF_FAN (hfan : FAN x V E) : (hypermapOf (HYP x V E)).Plain := by
  unfold Hypermap.Plain
  rw [(ELMS_OF_HYPERMAP_HYP hfan).2.1]
  exact funext ee_ee

end

end Kepler.Sample
