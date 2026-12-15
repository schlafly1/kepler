/-
Sample port, towards `adm_1` for the faces with more than three darts: two facts about a face of
a fully surrounded fan that the main estimate `JEJTVGB_std_concl` asks of a convex local fan.

* `face_chord`: an edge of the fan between two nodes of a face is an edge of the face;
* `face_diag`: for the standard fan of a contravening packing, two nodes of a face that are not
  joined by a dart of the face are at distance at least `2 h0`;
* `azim_lt_of_triple`: the order of the azimuth angles, from triple products;
* `face_wedge`: at a dart of a face, the angle of the face is the azimuth angle to the previous
  node, it is less than `π`, and every node of the face is in the wedge `wedgeGe` of the dart.
-/
import KeplerSample.Adm1Tri

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

/-! ### The dart before a dart of a face -/

/-- The dart before a dart of a face, with the convexity at the node. -/
theorem face_prev (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 p : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) (hp : p ∈ orbitMap (ffOfHyp 0 V E) d0) :
    ∃ r ∈ orbitMap (ffOfHyp 0 V E) d0, ffOfHyp 0 V E r = p ∧ r.2 = p.1 ∧
      0 < triple p.1 p.2 r.1 ∧
      ∀ t ∈ EE p.1 E, ¬(0 < triple p.1 p.2 t ∧ 0 < triple p.1 t r.1) := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hpD := orbit_subset hperm hd0 hp
  obtain ⟨r, hr⟩ := hperm.2.2 p
  have hrD : r ∈ dartsOfHyp E V := by
    by_contra hn
    rw [hperm.1 r hn] at hr
    exact hn (hr ▸ hpD)
  have hpr : p ∈ orbitMap (ffOfHyp 0 V E) r := ⟨1, Nat.zero_le _, hr.symm⟩
  have hro : r ∈ orbitMap (ffOfHyp 0 V E) d0 := by
    rw [← orbitMap_eq_of_mem hfinD hperm hd0 hp, orbitMap_eq_of_mem hfinD hperm hrD hpr]
    exact ⟨0, le_rfl, rfl⟩
  obtain ⟨c, hF, -, hT, hW⟩ := face_step hfan hfs (a := r.1) (b := r.2) hrD
  have hpc : p = (r.2, c) := by rw [← hr]; exact hF
  subst hpc
  exact ⟨r, hro, hr, rfl, hT, hW⟩

/-! ### Chords -/

/-- An edge of the fan between two nodes of a face is an edge of the face. -/
theorem face_chord (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 p q : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) (hp : p ∈ orbitMap (ffOfHyp 0 V E) d0)
    (hq : q ∈ orbitMap (ffOfHyp 0 V E) d0) (hE : {p.1, q.1} ∈ E) :
    (p.1, q.1) ∈ orbitMap (ffOfHyp 0 V E) d0 ∨ (q.1, p.1) ∈ orbitMap (ffOfHyp 0 V E) d0 := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hpD := orbit_subset hperm hd0 hp
  obtain ⟨r, hro, hr, hr2, -, hW⟩ := face_prev hfan hfs hd0 hp
  have hrD := orbit_subset hperm hd0 hro
  have hne : p.1 ≠ q.1 := graph_pair_ne hfan.2.1 hE
  by_cases h1 : q = ffOfHyp 0 V E p
  · left
    have : q.1 = p.2 := by rw [h1]; exact ff_fst hpD
    rw [this]; exact hp
  by_cases h2 : q = r
  · right
    rw [h2, ← hr2]; exact hro
  exfalso
  have T1 := face_convex hfan hfs (p := p) (q := q) hpD (orbit_mem_symm hfan hd0 hp hq)
    (fun h => hne (by rw [h])) h1
  have T2 := face_convex hfan hfs (p := r) (q := q) hrD (orbit_mem_symm hfan hd0 hro hq) h2
    (fun h => hne (by rw [h, hr]))
  rw [hr2, triple_rot] at T2
  exact hW q.1 hE ⟨T1, T2⟩

/-- Two nodes of a face of the standard fan that are not joined by a dart of the face are at
distance at least `2 h0`. -/
theorem face_diag (h : contravening V) {d0 p q : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp (ESTD V) V) (hp : p ∈ orbitMap (ffOfHyp 0 V (ESTD V)) d0)
    (hq : q ∈ orbitMap (ffOfHyp 0 V (ESTD V)) d0) (hne : p.1 ≠ q.1)
    (h1 : (p.1, q.1) ∉ orbitMap (ffOfHyp 0 V (ESTD V)) d0)
    (h2 : (q.1, p.1) ∉ orbitMap (ffOfHyp 0 V (ESTD V)) d0) : 2 * h0 < dist p.1 q.1 := by
  have hfan := CONTRAVENING_FAN h
  have hfs := CONTRAVENING_IMP_FULLY_SURROUNDED h
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  by_contra hd
  push Not at hd
  have hpV := (dart_edge hfan hfs (v := p.1) (u := p.2) (orbit_subset hperm hd0 hp)).2.1
  have hqV := (dart_edge hfan hfs (v := q.1) (u := q.2) (orbit_subset hperm hd0 hq)).2.1
  have hE : {p.1, q.1} ∈ ESTD V := ⟨p.1, q.1, hpV, hqV, hne, hd, rfl⟩
  rcases face_chord hfan hfs hd0 hp hq hE with h' | h'
  · exact h1 h'
  · exact h2 h'

/-! ### The wedge of a dart of a face -/

theorem azim_lt_of_triple {a b c z : Space} (h1 : 0 < triple a b c) (h2 : 0 < triple a b z)
    (h3 : 0 < triple a c z) : azim 0 a b c < azim 0 a b z := by
  have hb : ¬ Collinear ℝ {0, a, b} := not_collinear_of_triple h1.ne'
  have hc : ¬ Collinear ℝ {0, a, c} :=
    not_collinear_of_triple (b := c) (c := b) (by rw [triple_swap]; exact neg_ne_zero.2 h1.ne')
  have hz : ¬ Collinear ℝ {0, a, z} :=
    not_collinear_of_triple (b := z) (c := b) (by rw [triple_swap]; exact neg_ne_zero.2 h2.ne')
  obtain ⟨k, -, hk, hsin⟩ := triple_eq_sin_sub hb c z
  rw [hsin] at h3
  have hs : 0 < sin (azim 0 a b z - azim 0 a b c) := (pos_iff_pos_of_mul_pos h3).1 (hk hc hz)
  obtain ⟨-, c0, c1⟩ := mu_wedge h1
  obtain ⟨-, z0, z1⟩ := mu_wedge h2
  by_contra hle
  push Not at hle
  have := sin_nonpos_of_nonpos_of_neg_pi_le (x := azim 0 a b z - azim 0 a b c) (by linarith)
    (by linarith)
  linarith

/-- At a dart `p` of a face with the dart `r` before it: the angle of the face is the azimuth
angle to the node before, it is less than `π`, and the nodes of the face are in the wedge. -/
theorem face_wedge (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 r p q : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) (hr : r ∈ orbitMap (ffOfHyp 0 V E) d0)
    (hrp : ffOfHyp 0 V E r = p) (hq : q ∈ orbitMap (ffOfHyp 0 V E) d0) :
    azimDart V E p = azim 0 p.1 p.2 r.1 ∧ azim 0 p.1 p.2 r.1 < π ∧
      q.1 ∈ wedgeGe 0 p.1 p.2 r.1 := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hrD := orbit_subset hperm hd0 hr
  have hp : p ∈ orbitMap (ffOfHyp 0 V E) d0 := by rw [← hrp]; exact orbit_ff hfan hd0 hr
  have hpD := orbit_subset hperm hd0 hp
  obtain ⟨c, hF, -, hT, -⟩ := face_step hfan hfs (a := r.1) (b := r.2) hrD
  have hpc : p = (r.2, c) := by rw [← hrp]; exact hF
  subst hpc
  have hazim := dart_azim hfan hfs (a := r.1) (b := r.2) (c := c)
    (dart_edge hfan hfs (v := r.1) (u := r.2) hrD).1 hF
  have hb : ¬ Collinear ℝ {0, r.2, c} := not_collinear_of_triple hT.ne'
  obtain ⟨-, z0, z1⟩ := mu_wedge hT
  refine ⟨hazim, z1, ?_⟩
  show 0 ≤ azim 0 r.2 c q.1 ∧ azim 0 r.2 c q.1 ≤ azim 0 r.2 c r.1
  refine ⟨azim_nonneg _ _ _ _, ?_⟩
  by_cases h0 : q.1 = r.2
  · have hcol : Collinear ℝ ({0, r.2, q.1} : Set Space) := by
      rw [h0]
      have : ({0, r.2, r.2} : Set Space) = {0, r.2} := by simp
      rw [this]; exact collinear_pair ℝ _ _
    have : azim 0 r.2 c q.1 = 0 := by
      unfold azim; rw [if_pos (Or.inr hcol)]
    rw [this]; exact z0.le
  by_cases h1 : q = ffOfHyp 0 V E (r.2, c)
  · have : q.1 = c := by rw [h1]; exact ff_fst hpD
    rw [this, azim_self hb]; exact z0.le
  by_cases h2 : q = r
  · rw [h2]
  have T1 := face_convex hfan hfs (p := (r.2, c)) (q := q) hpD (orbit_mem_symm hfan hd0 hp hq)
    (fun h => h0 (by rw [h])) h1
  have T2 := face_convex hfan hfs (p := r) (q := q) hrD (orbit_mem_symm hfan hd0 hr hq) h2
    (fun h => h0 (by rw [h, hrp]))
  rw [triple_rot] at T2
  exact (azim_lt_of_triple T1 hT T2).le

end Kepler.Sample
