/-
Sample port: `EAPGLE` (`local/AYQJTMD.hl`), the bridge between the case breakdown and `ZITHLQN`.

* `XWITCCN_concl`: a configuration of an initial system with `taustar < 0` gives a minimizer
  in `BBprime` (`local/XWITCCN.hl`: `BBs` is compact and `taustar` continuous).  Stated, not
  proved here.
* `XWITCCN2`: then `BBprime2` is not empty (take the least index).
* `unadorned_MMs`: for an unadorned system, `MMs = BBprime2`.
* `AYQJTMD`: then `MMs` is not empty.
* `EAPGLE`: `XWITCCN_concl → EAPGLE_concl`.
* `lpMainEstimate_of_xwitccn`: the main estimate from `XWITCCN_concl`, `ScsArrows`,
  `ScsTerminals` and `LFLACKU_concl`.
-/
import KeplerSample.Zithlqn
import KeplerSample.Jejtvgb

namespace Kepler.Sample
open Set Function

/-- The conclusion of `XWITCCN`. -/
def XWITCCN_concl : Prop :=
  ∀ s ∈ sInitList, ∀ vv ∈ s.BBs, s.taustar vv < 0 → s.BBprime ≠ ∅

/-- `XWITCCN2`, for any system: a minimizer of least index. -/
theorem BBprime2_nonempty {s : Scs} (h : s.BBprime ≠ ∅) : s.BBprime2 ≠ ∅ := by
  have hne : (s.BBindex '' s.BBprime).Nonempty := (nonempty_iff_ne_empty.2 h).image _
  obtain ⟨vv, hvv, hi⟩ := Nat.sInf_mem hne
  exact nonempty_iff_ne_empty.1 ⟨vv, hvv, hi⟩

/-- `unadorned_MMs`. -/
theorem unadorned_MMs {s : Scs} (h : s.Unadorned) : s.MMs = s.BBprime2 := by
  obtain ⟨hlo, hhi, hstr, ha, hb⟩ := h
  ext vv
  refine ⟨fun hv => hv.1, fun hv => ⟨hv, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    rw [hstr] at hi
    exact hi.elim
  · intro i hi
    rw [hlo] at hi
    exact hi.elim
  · intro i hi
    rw [hhi] at hi
    exact hi.elim
  · intro i j
    rw [← ha]
    exact (hv.1.1.2.2.1 i j).1
  · intro i j
    rw [← hb]
    exact (hv.1.1.2.2.1 i j).2

theorem unadorned_mk (k : ℕ) (d : ℝ) (a b : ℕ → ℕ → ℝ) : (mkUnadorned k d a b).Unadorned :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `S_INIT_IS_UNADORNED`. -/
theorem sInit_unadorned {s : Scs} (h : s ∈ sInitList) : s.Unadorned := by
  simp only [sInitList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact unadorned_mk _ _ _ _

/-- `AYQJTMD`. -/
theorem AYQJTMD (hX : XWITCCN_concl) {s : Scs} (hs : s ∈ sInitList) {vv : ℕ → Space}
    (hvv : vv ∈ s.BBs) (hneg : s.taustar vv < 0) : s.MMs ≠ ∅ := by
  rw [unadorned_MMs (sInit_unadorned hs)]
  exact BBprime2_nonempty (hX s hs vv hvv hneg)

/-- `EAPGLE`. -/
theorem EAPGLE (hX : XWITCCN_concl) : EAPGLE_concl := by
  intro h
  refine ZITHLQN fun s hs vv hvv => ?_
  by_contra hneg
  exact AYQJTMD hX hs hvv (not_le.1 hneg) (h s hs)

/-- The main estimate, from `XWITCCN` and the case breakdown. -/
theorem lpMainEstimate_of_xwitccn (hX : XWITCCN_concl) (A : ScsArrows) (T : ScsTerminals)
    (h3 : LFLACKU_concl) : lpMainEstimate :=
  lpMainEstimate_of_breakdown (EAPGLE hX) A T h3

end Kepler.Sample
