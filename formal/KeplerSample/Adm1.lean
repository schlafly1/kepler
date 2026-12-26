/-
Sample port: `adm_1`, a part of Flyspeck's `MQMSMAB` (`tame/ssreflect/MQMSMAB-compiled.hl`, with
`ineq_tau4_tauVEF_std`, `ineq_tau5_tauVEF_std`, `ineq_tau6_tauVEF_std`): for a contravening
packing, `tauVEF` of a face is at least `d_tame` of its number of darts, from the main estimate.

* `FaceData.azim_in`: in the fan of a face, the angle and the wedge of a dart are the azimuth
  angle and the wedge to the node before;
* `FaceData.convex`: a face of a fully surrounded fan, with its own nodes and edges, is a convex
  local fan;
* `FaceData.tau_eq`: `tauVEF` of the face is `tau_fun` of that local fan;
* `adm1_big`: the faces with at least four darts, from `JEJTVGB_std_concl`;
* `adm1`: `adm_1`, and `tame_of_gaps4`: `MQMSMAB` from the main estimate and the four parts that
  are proved in later files.
-/
import KeplerSample.LocalDih

namespace Kepler.Sample
open Set Function Real

variable {V V' : Set Space} {E E' : Set (Set Space)} {d0 : Space × Space}
  {f : Set (Space × Space)}

local notation "fG" => ffOfHyp 0 V E
local notation "fO" => orbitMap (ffOfHyp 0 V (ESTD V)) d0

theorem rhoFun_lmfun {r : ℝ} (h : r ≤ 252 / 100) :
    rhoFun r = 1 + sol0 / π * (1 - lmfun (r / 2)) := by
  rw [lmfun_annulus h]
  unfold rhoFun h0
  rw [show (2 * (1.26 : ℝ) - 2)⁻¹ = 100 / 52 by norm_num]
  have := pi_ne_zero
  field_simp
  ring

namespace FaceData

/-- In the fan of a face, the angle and the wedge of a dart. -/
theorem azim_in (h : FaceData V E d0 f V' E') {r : Space × Space} (hr : r ∈ f) :
    azimInFan (fG r) E' = azim 0 (fG r).1 (fG r).2 r.1 ∧
      wedgeInFanGe (fG r) E' = wedgeGe 0 (fG r).1 (fG r).2 r.1 := by
  obtain ⟨a, b⟩ := r
  obtain ⟨t, hF, -, -, -⟩ := face_step h.fan h.fs (h.dart hr)
  have hr' := hr
  rw [h.hf] at hr'
  have hEE : EE b E' = {a, t} := by
    rw [h.hE, h.hf]; exact face_EE h.fan h.fs h.hd0 hr' hF
  have hFm := h.ff_mem hr
  rw [hF] at hFm
  have hat : a ≠ t := by
    rintro rfl
    exact h.swap_not_mem hr hFm
  have hn : 1 < (EE b E').ncard := by rw [hEE, ncard_pair hat]; norm_num
  have d1 : (b, t) ∈ dartsOfHyp E' V' := by rw [h.darts_eq]; exact Or.inl hFm
  have hc : azimCycle (EE b E') 0 b t = a := by
    have e := (h.nn_swap hr).1
    rw [hF] at e
    unfold nnOfHyp at e
    rw [if_pos d1] at e
    have e' : (b, azimCycle (EE b E') 0 b t) = (b, a) := e
    exact (Prod.mk.inj e').2
  rw [hF]
  constructor
  · simp only [azimInFan]; rw [if_pos hn, hc]
  · simp only [wedgeInFanGe]; rw [if_pos hn, hc]

/-- A face of a fully surrounded fan, with its own nodes and edges, is a convex local fan. -/
theorem convex (h : FaceData V E d0 f V' E') : convexLocalFan V' E' f := by
  refine ⟨?_, fun p hp => ?_⟩
  · obtain ⟨a, b, c, rfl, rfl, rfl⟩ := h
    exact face_localFan a b c
  · obtain ⟨r, hr, rfl⟩ := h.prev hp
    have hr' := hr
    rw [h.hf] at hr'
    obtain ⟨e1, e2⟩ := h.azim_in hr
    rw [e1, e2]
    refine ⟨(face_wedge h.fan h.fs h.hd0 hr' rfl hr').2.1.le, ?_⟩
    intro v hv
    rw [h.hV] at hv
    obtain ⟨q, hq, rfl⟩ := hv
    rw [h.hf] at hq
    exact (face_wedge h.fan h.fs h.hd0 hr' rfl hq).2.2

/-- `tauVEF` of a face is `tau_fun` of its local fan. -/
theorem tau_eq (h : FaceData V E d0 f V' E') (hV : ∀ v ∈ V, ‖v‖ ≤ 252 / 100)
    (h2 : 2 ≤ f.ncard) : tauVEF V E f = tauFun V' E' f := by
  unfold tauVEF tauFun
  have hterm : ∀ p ∈ f, azimDart V E p * (1 + sol0 / π * (1 - lmfun (hDart p))) =
      rhoFun ‖p.1‖ * azimInFan p E' := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := h.prev hp
    have hr' := hr
    rw [h.hf] at hr'
    have hw := face_wedge h.fan h.fs h.hd0 hr' rfl hr'
    rw [(h.azim_in hr).1, hw.1, rhoFun_lmfun (hV _
      (dart_edge h.fan h.fs (v := (fG r).1) (u := (fG r).2) (h.dart hp)).2.1)]
    unfold hDart
    ring
  rw [finsum_mem_congr rfl hterm, Nat.cast_sub h2]
  push_cast
  ring

end FaceData

/-- `adm_1` for the faces with at least four darts. -/
theorem adm1_big (h : contravening V) (hmain : lpMainEstimate)
    (hd0 : d0 ∈ dartsOfHyp (ESTD V) V) (h4 : 4 ≤ (fO).ncard) :
    dTame (fO).ncard ≤ tauVEF V (ESTD V) fO := by
  have hfan := CONTRAVENING_FAN h
  have hfs := CONTRAVENING_IMP_FULLY_SURROUNDED h
  have hD : FaceData V (ESTD V) d0 fO (nodesOf fO) (edgesOf fO) := ⟨hfan, hfs, hd0, rfl, rfl, rfl⟩
  have h6 := face_card_le h hd0
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hsub := orbit_subset hperm hd0
  have hcard : (nodesOf fO).ncard = (fO).ncard := (face_fst_injOn hfan hfs hd0).ncard_image
  have hVV : nodesOf fO ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact (dart_edge hfan hfs (v := p.1) (u := p.2) (hsub hp)).2.1
  rw [hD.tau_eq (fun v hv => (annulus_norm (h.2.1 hv)).2) (by omega), ← hcard]
  refine hmain.1 _ _ _ ⟨hD.convex, fun u hu v hv huv => h.1 u (hVV hu) v (hVV hv) huv,
    fun v hv => h.2.1 (hVV hv), by rw [hcard]; exact h4, by rw [hcard]; exact h6, ?_, ?_⟩
  · rintro v w ⟨hne, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hnE⟩
    exact (face_diag h hd0 hp hq hne (fun hin => hnE ⟨_, hin, rfl⟩)
      (fun hin => hnE ⟨_, hin, pair_comm _ _⟩)).le
  · rintro v w ⟨q, hq, he⟩
    have he' : ({q.1, q.2} : Set Space) = {v, w} := he
    rcases pair_eq_pair_iff.1 he' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2]; exact dart_dist h (a := q.1) (b := q.2) (hsub hq)
    · rw [← e1, ← e2, dist_comm]; exact dart_dist h (a := q.1) (b := q.2) (hsub hq)

/-- `adm_1`: `tauVEF` of a face is at least `d_tame` of its number of darts. -/
theorem adm1 (h : contravening V) (hmain : lpMainEstimate) :
    (hypermapOfFan V (ESTD V)).Adm1 (tauVEF V (ESTD V)) := by
  intro x hx
  have h9 := CRTTXAT h x hx
  by_cases h3 : ((hypermapOfFan V (ESTD V)).face x).ncard = 3
  · exact adm1_tri h hmain hx h3
  · obtain ⟨hd, -, -, hf⟩ := fan_elms (CONTRAVENING_FAN h)
    unfold Hypermap.face at h9 h3 ⊢
    rw [hd] at hx
    rw [hf] at h9 h3 ⊢
    exact adm1_big h hmain hx (by omega)

/-- `MQMSMAB`, from the main estimate and what is proved in later files: `tame_11b`, `tame_12o`, `adm_2`
and `adm_3`. -/
theorem tame_of_gaps4 (h : contravening V) (hmain : lpMainEstimate)
    (h11b : (hypermapOfFan V (ESTD V)).Tame11b) (h12 : (hypermapOfFan V (ESTD V)).Tame12o)
    (hadm2 : (hypermapOfFan V (ESTD V)).Adm2 (tauVEF V (ESTD V)))
    (hadm3 : (hypermapOfFan V (ESTD V)).Adm3 (tauVEF V (ESTD V))) :
    (hypermapOfFan V (ESTD V)).TamePlanarHypermap :=
  tame_of_gaps3 h h11b h12 ⟨adm1 h hmain, hadm2, hadm3⟩

end Kepler.Sample
