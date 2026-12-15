/-
Sample port: the cyclic enumeration of the nodes of a local fan (`exists_vv` of
`local/ZITHLQN.hl`).

`localFan_enum`: for a local fan `(V, E, FF)` there is `vv : ℕ → Space`, periodic with period
`CARD V` and injective modulo the period, such that `V` is the set of the `vv i`, `E` the set of
the `{vv i, vv (i+1)}` and `FF` the set of the `(vv i, vv (i+1))`.

Not Flyspeck's proof: `vv i` is the first entry of the `i`-th iterate of the face map on a dart of
`FF`; that a node has one dart in `FF` comes from `node_eq` (the node of a dart is the set of the
darts with the same first entry) and from the node map being an involution.
-/
import KeplerSample.TameCount
import KeplerSample.Oxaxucs
import KeplerSample.Scs

namespace Kepler.Sample
open Set Function

/-- If the orbit of `x` has `k` points and `f^[k] x = x`, the iterates of `x` repeat exactly
modulo `k`. -/
theorem iterate_eq_mod {γ : Type*} {f : γ → γ} (hf : Injective f) {x : γ} {k : ℕ}
    (hk : f^[k] x = x) (hcard : (orbitMap f x).ncard = k) {i j : ℕ}
    (h : f^[i] x = f^[j] x) : i % k = j % k := by
  wlog hij : i ≤ j generalizing i j
  · exact (this h.symm (by omega)).symm
  have h1 : f^[j - i] x = x := by
    apply hf.iterate i
    rw [← iterate_add_apply, Nat.add_sub_cancel' hij]
    exact h.symm
  have hper : IsPeriodicPt f k x := hk
  have h2 : f^[(j - i) % k] x = x := by
    rw [hper.iterate_mod_apply]
    exact h1
  by_cases hm : (j - i) % k = 0
  · exact (Nat.modEq_iff_dvd' hij).2 (Nat.dvd_of_mod_eq_zero hm)
  · exfalso
    obtain ⟨m, hmdef⟩ : ∃ m, m = (j - i) % k := ⟨_, rfl⟩
    rw [← hmdef] at h2 hm
    have hsub : orbitMap f x ⊆ (fun t => f^[t] x) '' (Finset.range m : Set ℕ) := by
      rintro y ⟨t, -, rfl⟩
      refine ⟨t % m, by simpa using Nat.mod_lt t (Nat.pos_of_ne_zero hm), ?_⟩
      exact (show IsPeriodicPt f m x from h2).iterate_mod_apply t
    have hfin : ((fun t => f^[t] x) '' (Finset.range m : Set ℕ)).Finite :=
      (Finset.finite_toSet _).image _
    have hle := ncard_le_ncard hsub hfin
    have hle2 : ((fun t => f^[t] x) '' (Finset.range m : Set ℕ)).ncard ≤ m := by
      refine (ncard_image_le (Finset.finite_toSet _)).trans ?_
      rw [ncard_coe_finset, Finset.card_range]
    have hpos : 0 < (orbitMap f x).ncard :=
      (ncard_pos (hfin.subset hsub)).2 ⟨x, 0, le_rfl, rfl⟩
    have : m < k := by
      rw [hmdef]
      exact Nat.mod_lt _ (by omega)
    omega

/-- `exists_vv`: the cyclic enumeration of a local fan. -/
theorem localFan_enum {V : Set Space} {E : Set (Set Space)} {FF : Set (Space × Space)}
    (h : localFan V E FF) :
    ∃ vv : ℕ → Space, periodic vv V.ncard ∧
      (∀ i j, vv i = vv j → i % V.ncard = j % V.ncard) ∧
      Scs.nodes vv = V ∧ Scs.edges vv = E ∧ Scs.darts vv = FF ∧ 0 < V.ncard := by
  obtain ⟨hfan, ⟨x, hxD, hFF⟩, hdih⟩ := h
  obtain ⟨eD, -, eN, eF⟩ := ELMS_OF_HYPERMAP_HYP hfan
  obtain ⟨hfinD, -, hpermN, hpermF, -⟩ := HYP_is_hypermap (x := 0) hfan
  simp only [dih2k, Hypermap.face, eD, eN, eF] at hdih
  rw [eD] at hxD
  have hFF' : FF = orbitMap (ffOfHyp 0 V E) x := by
    rw [hFF]
    unfold Hypermap.face
    rw [eF]
  obtain ⟨hcard, hunion, ⟨-, hfk⟩, -, ⟨-, hn2⟩⟩ := hdih
  have hf1 : ∀ p ∈ dartsOfHyp E V, (ffOfHyp 0 V E p).1 = p.2 := by
    intro p hp
    unfold ffOfHyp
    rw [if_pos hp]
  have hn1 : ∀ p ∈ dartsOfHyp E V, (nnOfHyp 0 V E p).1 = p.1 := by
    intro p hp
    unfold nnOfHyp
    rw [if_pos hp]
  have he1 : ∀ p ∈ dartsOfHyp E V, eeOfHyp 0 V E p = (p.2, p.1) := by
    intro p hp
    unfold eeOfHyp
    rw [if_pos hp]
  obtain ⟨d, hddef⟩ : ∃ d : ℕ → Space × Space, ∀ i, d i = (ffOfHyp 0 V E)^[i] x :=
    ⟨_, fun _ => rfl⟩
  have hd : ∀ i, d i ∈ dartsOfHyp E V := fun i => by
    rw [hddef]
    exact iterate_orbit hpermF i hxD
  have hFFd : ∀ y, y ∈ FF ↔ ∃ i, y = d i := by
    intro y
    rw [hFF']
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, (hddef i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, Nat.zero_le _, hddef i⟩
  have hdsucc : ∀ i, d (i + 1) = ffOfHyp 0 V E (d i) := fun i => by
    rw [hddef, hddef, iterate_succ_apply']
  have hk : (ffOfHyp 0 V E)^[FF.ncard] x = x := congrFun hfk x
  have hdk : ∀ i, d (i + FF.ncard) = d i := fun i => by
    rw [hddef, hddef, iterate_add_apply, hk]
  have hfinFF : FF.Finite := by
    rw [hFF']
    exact hfinD.subset (orbit_subset hpermF hxD)
  have hkpos : 0 < FF.ncard := (ncard_pos hfinFF).2 ⟨d 0, (hFFd _).2 ⟨0, rfl⟩⟩
  have hu : dartsOfHyp E V = FF ∪ nnOfHyp 0 V E '' FF := by
    have := hunion x hxD
    rwa [← hFF'] at this
  have hinter : FF ∩ nnOfHyp 0 V E '' FF = ∅ := by
    have h1 := ncard_union_add_ncard_inter FF (nnOfHyp 0 V E '' FF) hfinFF (hfinFF.image _)
    have h2 : (nnOfHyp 0 V E '' FF).ncard ≤ FF.ncard := ncard_image_le hfinFF
    rw [← hu, hcard] at h1
    exact (ncard_eq_zero (hfinFF.subset inter_subset_left)).1 (by omega)
  have hdisj : ∀ y ∈ FF, nnOfHyp 0 V E y ∉ FF := by
    intro y hy hny
    have : nnOfHyp 0 V E y ∈ FF ∩ nnOfHyp 0 V E '' FF := ⟨hny, mem_image_of_mem _ hy⟩
    rw [hinter] at this
    exact this
  have hord : ∀ y ∈ dartsOfHyp E V, ({y.1, y.2} : Set Space) ∈ E := by
    rintro ⟨a, b⟩ hy
    rcases hy with ho | ⟨h1, h2, h3⟩
    · exact ho
    · exfalso
      have h1' : a = b := h1
      subst h1'
      have hy : (a, a) ∈ dartsOfHyp E V := Or.inr ⟨rfl, h2, h3⟩
      have h3' : EE a E = ∅ := h3
      have hfy : ffOfHyp 0 V E (a, a) = (a, a) := by
        unfold ffOfHyp
        rw [if_pos hy]
        show (a, ivsAzimCycle (EE a E) 0 a a) = (a, a)
        unfold ivsAzimCycle
        rw [if_pos h3']
      have hny : nnOfHyp 0 V E (a, a) = (a, a) := by
        unfold nnOfHyp
        rw [if_pos hy]
        show (a, azimCycle (EE a E) 0 a a) = (a, a)
        rw [azimCycle_of_subset (by rw [h3']; exact empty_subset _)]
      have := hunion (a, a) hy
      rw [orbitMap_fixed hfy, image_singleton, hny, union_self] at this
      rw [this, ncard_singleton] at hcard
      omega
  have n2 : ∀ y, nnOfHyp 0 V E (nnOfHyp 0 V E y) = y := fun y => congrFun hn2 y
  have norb : ∀ y z, z ∈ orbitMap (nnOfHyp 0 V E) y → z = y ∨ z = nnOfHyp 0 V E y := by
    rintro y z ⟨m, -, rfl⟩
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [iterate_succ_apply']
      rcases ih with e | e
      · exact Or.inr (by rw [e])
      · exact Or.inl (by rw [e, n2])
  obtain ⟨vv, hvv⟩ : ∃ vv : ℕ → Space, ∀ i, vv i = (d i).1 := ⟨_, fun _ => rfl⟩
  have hsnd : ∀ i, (d i).2 = vv (i + 1) := fun i => by
    rw [hvv, hdsucc, hf1 _ (hd i)]
  have hdi : ∀ i, d i = (vv i, vv (i + 1)) := fun i => Prod.ext (hvv i).symm (hsnd i)
  have P1 : ∀ i, vv (i + FF.ncard) = vv i := fun i => by rw [hvv, hvv, hdk]
  have P2 : ∀ i j, vv i = vv j → i % FF.ncard = j % FF.ncard := by
    intro i j hij
    have hE : vv (i + 1) ∈ EE (vv i) E := by
      have := hord (d i) (hd i)
      rw [hdi] at this
      exact this
    have hnode := node_eq hfan hE
    have hj : d j ∈ {p | p ∈ dartsOfHyp E V ∧ p.1 = vv i} := ⟨hd j, by rw [← hvv, hij]⟩
    rw [← hnode, ← hdi] at hj
    have hdd : d j = d i := by
      rcases norb _ _ hj with e | e
      · exact e
      · exact absurd ((hFFd _).2 ⟨j, e.symm⟩) (hdisj _ ((hFFd _).2 ⟨i, rfl⟩))
    rw [hddef, hddef] at hdd
    exact (iterate_eq_mod hpermF.2.1 hk (by rw [← hFF']) hdd).symm
  have hnodes : Scs.nodes vv = V := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      have := hord (d i) (hd i)
      rw [hdi] at this
      exact hfan.1 ⟨_, this, by simp⟩
    · intro hv
      have hy : ∃ y ∈ dartsOfHyp E V, y.1 = v := by
        by_cases hE : EE v E = ∅
        · exact ⟨(v, v), Or.inr ⟨rfl, hv, hE⟩, rfl⟩
        · obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hE
          exact ⟨(v, w), Or.inl hw, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hy
      rw [hu] at hy
      rcases hy with hy | ⟨z, hz, rfl⟩
      · obtain ⟨i, rfl⟩ := (hFFd _).1 hy
        exact ⟨i, hvv i⟩
      · obtain ⟨i, rfl⟩ := (hFFd _).1 hz
        exact ⟨i, by rw [hn1 _ (hd i)]; exact hvv i⟩
  have hedges : Scs.edges vv = E := by
    ext e
    constructor
    · rintro ⟨i, rfl⟩
      have := hord (d i) (hd i)
      rw [hdi] at this
      exact this
    · intro he
      obtain ⟨a, b, -, rfl⟩ := ncard_eq_two.1 (hfan.2.1 e he).2
      have hab : (a, b) ∈ dartsOfHyp E V := Or.inl he
      rw [hu] at hab
      rcases hab with hy | ⟨z, hz, hzn⟩
      · obtain ⟨i, hi⟩ := (hFFd _).1 hy
        rw [hdi] at hi
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
        exact ⟨i, rfl⟩
      · obtain ⟨i, rfl⟩ := (hFFd _).1 hz
        have e1 : d i = ffOfHyp 0 V E (d (i + FF.ncard - 1)) := by
          rw [← hdsucc, show i + FF.ncard - 1 + 1 = i + FF.ncard by omega, hdk]
        rw [e1, nn_ff hfan, he1 _ (hd _), hdi] at hzn
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzn
        exact ⟨i + FF.ncard - 1, pair_comm _ _⟩
  have hdarts : Scs.darts vv = FF := by
    ext y
    rw [hFFd]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (hdi i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (hdi i).symm⟩
  have hmod : ∀ i, vv (i % FF.ncard) = vv i :=
    (show Function.Periodic vv FF.ncard from P1).map_mod_nat
  have hVk : V.ncard = FF.ncard := by
    have e : V = vv '' (Finset.range FF.ncard : Set ℕ) := by
      rw [← hnodes]
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i % FF.ncard, by simpa using Nat.mod_lt i hkpos, hmod i⟩
      · rintro ⟨i, -, rfl⟩
        exact ⟨i, rfl⟩
    have inj : InjOn vv (Finset.range FF.ncard : Set ℕ) := by
      intro i hi j hj hij
      have hi' : i < FF.ncard := by simpa using hi
      have hj' : j < FF.ncard := by simpa using hj
      have := P2 i j hij
      rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this
    rw [e, inj.ncard_image, ncard_coe_finset, Finset.card_range]
  rw [hVk]
  exact ⟨vv, P1, P2, hnodes, hedges, hdarts, hkpos⟩

end Kepler.Sample
