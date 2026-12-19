/-
Sample port, stage 20 of `linear_programming_results`: `lp_tau` for the fan with a diagonal of
a face with six darts (`formal_lp/hypermap/ineqs/lp_main_estimate.vhl`, section `Split6` of
section `LpTau`).

* `face_iter_inj`: the darts of a face are different;
* `hex_names`: the darts of a face with six darts;
* `lp_tau_split6`.
-/
import KeplerSample.LpSplit5

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)} {v w : Space}

/-- The first darts of a face, as many as the face has, are different. -/
theorem face_iter_inj (h : lpFan V E) {d : Space × Space} (hd : d ∈ dartsOfHyp E V) {K : ℕ}
    (hK : ((hypermapOfFan V E).face d).ncard = K + 1) :
    ∀ i j, i ≤ K → j ≤ K → (fFan V E)^[i] d = (fFan V E)^[j] d → i = j := by
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  obtain ⟨n, K', -, -, -, hinj, hcard⟩ := chain_full h.1 h.2.1 hd
  rw [lp_face_eq h.1, hcard] at hK
  obtain rfl : K' = K := by omega
  rw [hF]
  exact hinj

/-- The darts of a face with six darts. -/
theorem hex_names (h : lpFan V E) (hd : (v, w) ∈ dartsOfHyp E V)
    (h6 : ((hypermapOfFan V E).face (v, w)).ncard = 6) :
    ∃ c s t u : Space, fFan V E (v, w) = (w, c) ∧ fFan V E (w, c) = (c, s) ∧
      fFan V E (c, s) = (s, t) ∧ fFan V E (s, t) = (t, u) ∧ fFan V E (t, u) = (u, v) ∧
      fFan V E (u, v) = (v, w) := by
  obtain ⟨hper, -⟩ := lp_face_iter h hd (K := 5) h6
  have step : ∀ {a b : Space}, (a, b) ∈ dartsOfHyp E V →
      ∃ x, fFan V E (a, b) = (b, x) ∧ (b, x) ∈ dartsOfHyp E V := by
    intro a b hab
    have e : fFan V E (a, b) = (b, (fFan V E (a, b)).2) := Prod.ext (fFan_fst h hab) rfl
    exact ⟨_, e, by rw [← e]; exact fFan_mem h.1 hab⟩
  obtain ⟨c, f1, m1⟩ := step hd
  obtain ⟨s, f2, m2⟩ := step m1
  obtain ⟨t, f3, m3⟩ := step m2
  obtain ⟨u, f4, m4⟩ := step m3
  obtain ⟨x, f5, m5⟩ := step m4
  have f6 : fFan V E (u, x) = (v, w) := by
    have e : (fFan V E)^[6] (v, w) = fFan V E (u, x) := by
      show fFan V E (fFan V E (fFan V E (fFan V E (fFan V E (fFan V E (v, w)))))) = _
      rw [f1, f2, f3, f4, f5]
    rw [← e]
    exact hper
  have hx : x = v := by
    have := fFan_fst h m5
    rw [f6] at this
    exact this.symm
  rw [hx] at f5 f6
  exact ⟨c, s, t, u, f1, f2, f3, f4, f5, f6⟩

/-- `lp_tau_split6`. -/
theorem lp_tau_split6 (hpro : JEJTVGB_pent_pro_concl) (iflat : Flyspeck.r_6988401556)
    (h : lpFan V E) (htau : lpTau V E) (hd : (v, w) ∈ dartsOfHyp E V)
    (h6 : ((hypermapOfFan V E).face (v, w)).ncard = 6)
    (b5 : y5Fan V E (v, w) ≤ 252 / 100) (b6 : y6Fan (v, w) ≤ 252 / 100)
    (b8 : y8Fan V E (v, w) ≤ 252 / 100) (b9 : y9Fan V E (v, w) ≤ 252 / 100)
    (b2 : yeFan ((fFan V E)^[2] (v, w)) ≤ 252 / 100)
    (b3 : yeFan ((fFan V E)^[3] (v, w)) ≤ 252 / 100)
    (b4 : y4'Fan V E (v, w) ≤ Flyspeck.sqrt8) : lpTau V (addDiag V E (v, w)) := by
  have hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard := by omega
  have hl' := lpFan_add_diag h hd hk
  obtain ⟨c, s, t, u, f1, f2, f3, f4, f5, f6⟩ := hex_names h hd h6
  have hu : fInvFan V E (v, w) = (u, v) := fInv_of_fFan f6
  have ht : fInvFan V E (u, v) = (t, u) := fInv_of_fFan f5
  obtain ⟨hadd, -, hmt, hm, hdc, -, -, -, G4, G5, gen, -, -, -, -, I5, -⟩ :=
    add_diag_maps h hd hk hu ht f1
  have e1 : (fFan V E)^[1] (v, w) = (w, c) := f1
  have e2 : (fFan V E)^[2] (v, w) = (c, s) := by
    show fFan V E (fFan V E (v, w)) = (c, s)
    rw [f1, f2]
  have e3 : (fFan V E)^[3] (v, w) = (s, t) := by
    show fFan V E (fFan V E (fFan V E (v, w))) = (s, t)
    rw [f1, f2, f3]
  have e4 : (fFan V E)^[4] (v, w) = (t, u) := by
    show fFan V E (fFan V E (fFan V E (fFan V E (v, w)))) = (t, u)
    rw [f1, f2, f3, f4]
  have hinj := face_iter_inj h hd (K := 5) h6
  have hcs : (c, s) ∈ dartsOfHyp E V := by
    have := fFan_mem h.1 hdc
    rwa [f2] at this
  have hst : (s, t) ∈ dartsOfHyp E V := by
    have := fFan_mem h.1 hcs
    rwa [f3] at this
  have H3 : fFan V (addDiag V E (v, w)) (c, s) = (s, t) :=
    (gen (c, s) hcs
      (fun hq => by
        have := hinj 2 0 (by omega) (by omega) (e2.trans hq)
        omega)
      (fun hq => by
        have := hinj 2 4 (by omega) (by omega) ((e2.trans hq).trans e4.symm)
        omega)).trans f3
  have H2 : fFan V (addDiag V E (v, w)) (w, c) = (c, s) :=
    (gen (w, c) hdc
      (fun hq => by
        have := hinj 1 0 (by omega) (by omega) (e1.trans hq)
        omega)
      (fun hq => by
        have := hinj 1 4 (by omega) (by omega) ((e1.trans hq).trans e4.symm)
        omega)).trans f2
  have H4 : fFan V (addDiag V E (v, w)) (s, t) = (t, u) :=
    (gen (s, t) hst
      (fun hq => by
        have := hinj 3 0 (by omega) (by omega) (e3.trans hq)
        omega)
      (fun hq => by
        have := hinj 3 4 (by omega) (by omega) ((e3.trans hq).trans e4.symm)
        omega)).trans f4
  obtain ⟨u2, e, -, -, -, -, hcard, -⟩ := face_add_diag h hd hk
  have eu2 : u2 = u := (Prod.mk.inj (e.symm.trans hu)).1
  rw [eu2] at hcard
  have h5' : ((hypermapOfFan V (addDiag V E (v, w))).face (u, w)).ncard = 5 := by omega
  have hdu : (u, w) ∈ dartsOfHyp (addDiag V E (v, w)) V := by
    rw [hadd, darts_insert h.1 h.2.1]
    exact Or.inr (Or.inr rfl)
  obtain ⟨-, -, -, a5, a6, a9⟩ := ys_split_eq2 h hd hk hu
  have a8 : y8Fan V (addDiag V E (v, w)) (u, w) = yeFan ((fFan V E)^[3] (v, w)) := by
    unfold y8Fan y5Fan
    rw [I5, fInv_of_fFan H4, e3]
  have a2 : (fFan V (addDiag V E (v, w)))^[2] (u, w) = (fFan V E)^[2] (v, w) := by
    show fFan V (addDiag V E (v, w)) (fFan V (addDiag V E (v, w)) (u, w)) = _
    rw [G4, H2, e2]
  refine lpTau_add_diag h htau hd hk hu (split_tri_flat iflat h hd hk b5 b6 b4) ?_
  have key := ineq_tau5_pro_tauVEF_aux hpro hl' hdu h5' (by rw [a5]; exact b8)
    (by rw [a8]; exact b3) (by rw [a9]; exact b9) (by rw [a2]; exact b2)
    ⟨by rw [a6]; exact y4'_lo_2h0 h hd hk, by rw [a6]; exact b4⟩
  linarith

end Kepler.Sample
