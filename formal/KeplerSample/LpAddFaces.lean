/-
Sample port, stage 16 of `linear_programming_results`: the faces of the hypermap of a fan with
one more edge, a diagonal of a face (`formal_lp/hypermap/ssreflect/add_triangle.vhl`,
`face_split_fan_face`, `face_split_fan_face_explicit`, and `faces_add_diag` of
`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`).

* `lp_face_eq`, `lp_mem_faceSet`, `lp_face_eq_of_mem`: faces of the hypermap of a fan as orbits
  of the face map;
* `orbit_periodic`: an orbit with a period;
* `chain_full`: the chain of the nodes of a face, with its period and the number of its darts;
* `orbits_add_diag`: the orbits of the face map of the fan with the diagonal;
* `face_add_diag`: the triangle `{(v, w), (w, u), (u, v)}`, the other part of the face, with
  the numbers of their darts, and the faces that do not change;
* `faces_add_diag`: the set of the faces.
-/
import KeplerSample.LpAddFace

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

/-- A face of the hypermap of a fan is an orbit of the face map. -/
theorem lp_face_eq (hfan : FAN 0 V E) (d : Space × Space) :
    (hypermapOfFan V E).face d = orbitMap (ffOfHyp 0 V E) d := by
  rw [← (fan_elms hfan).2.2.2]
  rfl

theorem lp_mem_faceSet (hfan : FAN 0 V E) {f : Set (Space × Space)} :
    f ∈ (hypermapOfFan V E).faceSet ↔ ∃ d ∈ dartsOfHyp E V, f = (hypermapOfFan V E).face d := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, by rwa [(fan_elms hfan).1] at hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, by rw [(fan_elms hfan).1]; exact hd, rfl⟩

/-- A dart of a face has the same face. -/
theorem lp_face_eq_of_mem (hfan : FAN 0 V E) {p q : Space × Space}
    (hq : q ∈ (hypermapOfFan V E).face p) :
    (hypermapOfFan V E).face q = (hypermapOfFan V E).face p := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  rw [← (fan_elms hfan).2.2.2] at hperm
  exact orbitMap_eq (perm_perPerm hfinD hperm) hq

/-- An orbit with a period. -/
theorem orbit_periodic {α : Type*} {f : α → α} {x : α} {m : ℕ} (hm : 0 < m)
    (hp : f^[m] x = x) : orbitMap f x = {y | ∃ i, i < m ∧ y = f^[i] x} := by
  ext y
  constructor
  · rintro ⟨n, -, rfl⟩
    exact ⟨n % m, Nat.mod_lt _ hm,
      ((show IsPeriodicPt f m x from hp).iterate_mod_apply n).symm⟩
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, Nat.zero_le _, rfl⟩

/-- The chain of the nodes of a face, with its period and the number of darts of the face. -/
theorem chain_full (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) :
    ∃ (n : ℕ → Space) (K : ℕ), FaceChain V E n K ∧
      (∀ j, (ffOfHyp 0 V E)^[j] d0 = (n j, n (j + 1))) ∧
      (ffOfHyp 0 V E)^[K + 1] d0 = d0 ∧
      (∀ i j, i ≤ K → j ≤ K → (ffOfHyp 0 V E)^[i] d0 = (ffOfHyp 0 V E)^[j] d0 → i = j) ∧
      (orbitMap (ffOfHyp 0 V E) d0).ncard = K + 1 := by
  obtain ⟨n, K, hC, hpair, hper, hinj⟩ := exists_chain hfan hfs hd0
  have hD : FaceData V E d0 (orbitMap (ffOfHyp 0 V E) d0) (nodesOf (orbitMap (ffOfHyp 0 V E) d0))
      (edgesOf (orbitMap (ffOfHyp 0 V E) d0)) := ⟨hfan, hfs, hd0, rfl, rfl, rfl⟩
  obtain ⟨K', hcard, -, hper', hmin⟩ := hD.period
  refine ⟨n, K, hC, hpair, hper, hinj, ?_⟩
  rw [hcard]
  rcases lt_trichotomy K' K with hlt | rfl | hlt
  · have := hinj 0 (K' + 1) (by omega) (by omega) (hper' d0 hD.mem0).symm
    omega
  · rfl
  · exact absurd hper (hmin (K + 1) (by omega) (by omega))

/-- The orbits of the face map of the fan with the diagonal `{w, u}`. -/
theorem orbits_add_diag (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) :
    ∃ u : Space, addDiag V E (v, w) = insert {w, u} E ∧ ffOfHyp 0 V E (u, v) = (v, w) ∧
      {u, w} ∉ E ∧
      orbitMap (ffOfHyp 0 V (insert {w, u} E)) (v, w) = {(v, w), (w, u), (u, v)} ∧
      orbitMap (ffOfHyp 0 V (insert {w, u} E)) (u, w) =
        insert (u, w) (orbitMap (ffOfHyp 0 V E) (v, w) \ {(v, w), (u, v)}) ∧
      (u, v) ∈ orbitMap (ffOfHyp 0 V E) (v, w) ∧ v ≠ w ∧ w ≠ u ∧ u ≠ v ∧
      ∀ d ∈ dartsOfHyp E V, d ∉ orbitMap (ffOfHyp 0 V E) (v, w) →
        orbitMap (ffOfHyp 0 V (insert {w, u} E)) d = orbitMap (ffOfHyp 0 V E) d := by
  obtain ⟨t, u, c, hadd, hnE, hmt, hm, -, f1, f2, f3, g1, g2, g4, g5, gen⟩ :=
    ff_add_diag h hd hk
  have hl' := lpFan_add_diag h hd hk
  rw [hadd] at g1 g2 g4 g5 gen hl'
  have hvw : v ≠ w := (dart_edge h.1 h.2.1 hd).2.2.2.2.2
  have huv : u ≠ v := (dart_edge h.1 h.2.1 hm).2.2.2.2.2
  have htu : t ≠ u := (dart_edge h.1 h.2.1 hmt).2.2.2.2.2
  have hwu : w ≠ u := graph_pair_ne hl'.1.2.1 (Or.inl rfl)
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) h.1
  have hinjF := hperm.2.1
  have g3 : ffOfHyp 0 V (insert {w, u} E) (u, v) = (v, w) := by
    rw [gen (u, v) hm (fun hq => huv (Prod.mk.inj hq).1) (fun hq => htu (Prod.mk.inj hq).1.symm)]
    exact f2
  obtain ⟨n, K, -, -, hper, hinj, hcard⟩ := chain_full h.1 h.2.1 hd
  have hk' := hk
  rw [lp_face_eq h.1, hcard] at hk'
  obtain ⟨K0, rfl⟩ : ∃ K0, K = K0 + 1 := ⟨K - 1, by omega⟩
  have hK1 : (ffOfHyp 0 V E)^[K0 + 1] (v, w) = (u, v) :=
    hinjF (((iterate_succ_apply' _ (K0 + 1) _).symm.trans hper).trans f2.symm)
  have hK2 : (ffOfHyp 0 V E)^[K0] (v, w) = (t, u) :=
    hinjF (((iterate_succ_apply' _ K0 _).symm.trans hK1).trans f1.symm)
  have hiter : ∀ i, 1 ≤ i → i ≤ K0 →
      (ffOfHyp 0 V (insert {w, u} E))^[i] (u, w) = (ffOfHyp 0 V E)^[i] (v, w) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      exact g4.trans f3.symm
    | succ i hi ih =>
      intro hle
      rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]
      exact gen _ (iterate_orbit hperm i hd)
        (fun hq => by
          have := hinj i 0 (by omega) (by omega) hq
          omega)
        (fun hq => by
          have := hinj i K0 (by omega) (by omega) (hq.trans hK2.symm)
          omega)
  have hpK : (ffOfHyp 0 V (insert {w, u} E))^[K0 + 1] (u, w) = (u, w) := by
    rw [iterate_succ_apply', hiter K0 (by omega) le_rfl, hK2]
    exact g5
  have hp3 : (ffOfHyp 0 V (insert {w, u} E))^[3] (v, w) = (v, w) := by
    show ffOfHyp 0 V (insert {w, u} E) (ffOfHyp 0 V (insert {w, u} E)
      (ffOfHyp 0 V (insert {w, u} E) (v, w))) = (v, w)
    rw [g1, g2, g3]
  have g12 : ffOfHyp 0 V (insert {w, u} E) (ffOfHyp 0 V (insert {w, u} E) (v, w)) = (u, v) := by
    rw [g1, g2]
  refine ⟨u, hadd, f2, hnE, ?_, ?_, ⟨K0 + 1, Nat.zero_le _, hK1.symm⟩, hvw, hwu, huv, ?_⟩
  · rw [orbit_periodic (by norm_num) hp3]
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl g1)
      · exact Or.inr (Or.inr g12)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, g1.symm⟩
      · exact ⟨2, by norm_num, g12.symm⟩
  · rw [orbit_periodic (Nat.succ_pos _) hpK, orbit_periodic (Nat.succ_pos _) hper]
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact Or.inl rfl
      · right
        rw [hiter i hpos (by omega)]
        refine ⟨⟨i, by omega, rfl⟩, ?_⟩
        rintro (hq | hq)
        · have := hinj i 0 (by omega) (by omega) hq
          omega
        · have := hinj i (K0 + 1) (by omega) (by omega) (hq.trans hK1.symm)
          omega
    · rintro (rfl | ⟨⟨j, hj, rfl⟩, hnot⟩)
      · exact ⟨0, Nat.succ_pos _, rfl⟩
      · have j0 : j ≠ 0 := by
          rintro rfl
          exact hnot (Or.inl rfl)
        have jK : j ≠ K0 + 1 := by
          rintro rfl
          exact hnot (Or.inr hK1)
        exact ⟨j, by omega, (hiter j (by omega) (by omega)).symm⟩
  · intro d hdd hnot
    have key : ∀ m, (ffOfHyp 0 V (insert {w, u} E))^[m] d = (ffOfHyp 0 V E)^[m] d := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ih]
        refine gen _ (iterate_orbit hperm m hdd) ?_ ?_
        · intro hq
          exact hnot (orbit_mem_symm h.1 hdd ⟨m, Nat.zero_le _, hq.symm⟩
            ⟨0, Nat.zero_le _, rfl⟩)
        · intro hq
          have h1 : d ∈ orbitMap (ffOfHyp 0 V E) (t, u) :=
            orbit_mem_symm h.1 hdd ⟨m, Nat.zero_le _, hq.symm⟩ ⟨0, Nat.zero_le _, rfl⟩
          rw [orbitMap_eq_of_mem hfinD hperm hd ⟨K0, Nat.zero_le _, hK2.symm⟩] at h1
          exact hnot h1
    ext y
    constructor
    · rintro ⟨m, -, rfl⟩
      exact ⟨m, Nat.zero_le _, key m⟩
    · rintro ⟨m, -, rfl⟩
      exact ⟨m, Nat.zero_le _, (key m).symm⟩

/-- `face_split_fan_face_explicit` and `face_split_fan_face`: the faces of the hypermap of the
fan with the diagonal `{w, u}`. -/
theorem face_add_diag (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) :
    ∃ u : Space, fInvFan V E (v, w) = (u, v) ∧ addDiag V E (v, w) = insert {w, u} E ∧
      (hypermapOfFan V (addDiag V E (v, w))).face (v, w) = {(v, w), (w, u), (u, v)} ∧
      ((hypermapOfFan V (addDiag V E (v, w))).face (v, w)).ncard = 3 ∧
      (hypermapOfFan V (addDiag V E (v, w))).face (u, w) =
        insert (u, w) ((hypermapOfFan V E).face (v, w) \ {(v, w), (u, v)}) ∧
      ((hypermapOfFan V (addDiag V E (v, w))).face (u, w)).ncard + 1 =
        ((hypermapOfFan V E).face (v, w)).ncard ∧
      ∀ d ∈ dartsOfHyp E V, d ∉ (hypermapOfFan V E).face (v, w) →
        (hypermapOfFan V (addDiag V E (v, w))).face d = (hypermapOfFan V E).face d := by
  obtain ⟨u, hadd, f2, hnE, hA, hB, huvmem, hvw, hwu, huv, hC⟩ := orbits_add_diag h hd hk
  have hfan' := fan_add_diag h hd hk
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) h.1
  have e : fInvFan V E (v, w) = (u, v) := by
    rw [← f2, ← hF]
    exact fInv_fFan _
  have hk' := hk
  rw [lp_face_eq h.1] at hk'
  refine ⟨u, e, hadd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lp_face_eq hfan', hadd]
    exact hA
  · rw [lp_face_eq hfan', hadd, hA]
    exact ncard_eq_three.2 ⟨_, _, _, fun hq => hvw (Prod.mk.inj hq).1,
      fun hq => huv (Prod.mk.inj hq).1.symm, fun hq => hwu (Prod.mk.inj hq).1, rfl⟩
  · rw [lp_face_eq hfan', hadd, lp_face_eq h.1]
    exact hB
  · rw [lp_face_eq hfan', hadd, lp_face_eq h.1, hB]
    have hfin : (orbitMap (ffOfHyp 0 V E) (v, w)).Finite := hfinD.subset (orbit_subset hperm hd)
    have hnotin : (u, w) ∉ orbitMap (ffOfHyp 0 V E) (v, w) \ {(v, w), (u, v)} := fun hx =>
      hnE (dart_edge h.1 h.2.1 (orbit_subset hperm hd hx.1)).1
    have hsub : ({(v, w), (u, v)} : Set (Space × Space)) ⊆ orbitMap (ffOfHyp 0 V E) (v, w) :=
      insert_subset_iff.2 ⟨⟨0, Nat.zero_le _, rfl⟩, singleton_subset_iff.2 huvmem⟩
    have hne : ((v, w) : Space × Space) ≠ (u, v) := fun hq => huv (Prod.mk.inj hq).1.symm
    rw [ncard_insert_of_notMem hnotin (hfin.subset sdiff_subset), ncard_sdiff hsub,
      ncard_pair hne]
    omega
  · intro d hdd hnot
    rw [lp_face_eq h.1] at hnot
    rw [lp_face_eq hfan', hadd, lp_face_eq h.1]
    exact hC d hdd hnot

/-- `faces_add_diag`: the faces of the hypermap of the fan with the diagonal. -/
theorem faces_add_diag (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) :
    ∃ u : Space, fInvFan V E (v, w) = (u, v) ∧
      (hypermapOfFan V (addDiag V E (v, w))).faceSet =
        {(hypermapOfFan V (addDiag V E (v, w))).face (v, w),
          (hypermapOfFan V (addDiag V E (v, w))).face (u, w)} ∪
        ((hypermapOfFan V E).faceSet \ {(hypermapOfFan V E).face (v, w)}) := by
  obtain ⟨u, e, hadd, hA, -, hB, -, hC⟩ := face_add_diag h hd hk
  have hfan' := fan_add_diag h hd hk
  have hdarts' : dartsOfHyp (addDiag V E (v, w)) V = dartsOfHyp E V ∪ {(w, u), (u, w)} := by
    rw [hadd]
    exact darts_insert h.1 h.2.1 w u
  refine ⟨u, e, ?_⟩
  ext f
  rw [lp_mem_faceSet hfan']
  constructor
  · rintro ⟨d, hdd, rfl⟩
    rw [hdarts'] at hdd
    rcases hdd with hdd | hdd | hdd
    · by_cases hin : d ∈ (hypermapOfFan V E).face (v, w)
      · by_cases hd1 : d = (v, w) ∨ d = (u, v)
        · exact Or.inl (Or.inl (lp_face_eq_of_mem hfan' (by
            rw [hA]
            rcases hd1 with hd1 | hd1
            · exact Or.inl hd1
            · exact Or.inr (Or.inr hd1))))
        · exact Or.inl (Or.inr (lp_face_eq_of_mem hfan' (by
            rw [hB]
            exact Or.inr ⟨hin, hd1⟩)))
      · right
        rw [hC d hdd hin]
        exact ⟨(lp_mem_faceSet h.1).2 ⟨d, hdd, rfl⟩, fun hq => hin (by
          rw [← hq]
          exact mem_orbitMap.2 ⟨0, rfl⟩)⟩
    · exact Or.inl (Or.inl (lp_face_eq_of_mem hfan' (by
        rw [hA]
        exact Or.inr (Or.inl hdd))))
    · have hdd' : d = (u, w) := hdd
      rw [hdd']
      exact Or.inl (Or.inr rfl)
  · rintro ((hf | hf) | ⟨hf, hne⟩)
    · exact ⟨(v, w), by rw [hdarts']; exact Or.inl hd, hf⟩
    · exact ⟨(u, w), by rw [hdarts']; exact Or.inr (Or.inr rfl), hf⟩
    · obtain ⟨d, hdd, rfl⟩ := (lp_mem_faceSet h.1).1 hf
      have hin : d ∉ (hypermapOfFan V E).face (v, w) := fun hin =>
        hne (lp_face_eq_of_mem h.1 hin)
      exact ⟨d, by rw [hdarts']; exact Or.inl hdd, (hC d hdd hin).symm⟩

end Kepler.Sample
