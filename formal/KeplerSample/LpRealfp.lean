/-
Sample port, stage 35 of `linear_programming_results`: the link to realfp.  A linear program
generated from a graph and checked by `Tame.leafCheck` has no solution, so the rows cannot all
hold at a packing.

* `lpPoint vs val`: the point `ℕ → ℝ` of the values of the variables `vs`;
* `toIRow_holds`: a row that holds gives a row of realfp that holds at the point;
* `varBox_holds`: the values of the variables are in their bounds;
* `false_of_leafCheck`: rows that hold at a contravening packing cannot pass `Tame.leafCheck`.
-/
import KeplerSample.LpConst
import KeplerTame.LpRealfp
import RealFPMathlib.LP.IntTree

namespace Kepler.Sample
open Set Function Real RealFP.LP.F

/-- The point of the linear program: the value of the variable of each column. -/
noncomputable def lpPoint (vs : List Tame.Var) (val : Tame.Var → ℝ) (j : ℕ) : ℝ :=
  match vs[j]? with
  | some v => val v
  | none => 0

theorem lpPoint_idx {vs : List Tame.Var} {val : Tame.Var → ℝ} {idx : Tame.Var → ℕ}
    {v : Tame.Var} (h : vs[idx v]? = some v) : lpPoint vs val (idx v) = val v := by
  unfold lpPoint
  rw [h]

theorem toIRow_aux {vs : List Tame.Var} {val : Tame.Var → ℝ} {idx : Tame.Var → ℕ}
    {es : List (Tame.Var × ℚ × ℚ)} {c : List ℝ}
    (hok : ∀ e ∈ es, vs[idx e.1]? = some e.1)
    (h : List.Forall₂ (fun (p : Tame.Var × ℚ × ℚ) (ck : ℝ) =>
      (p.2.1 : ℝ) ≤ ck ∧ ck ≤ (p.2.2 : ℝ)) es c) :
    EnclRow (es.map fun e => (idx e.1, e.2.1, e.2.2)) (fun k => c.getD k 0) ∧
      linA (es.map fun e => (idx e.1, e.2.1, e.2.2)) (fun k => c.getD k 0) (lpPoint vs val) =
        (List.zipWith (fun (p : Tame.Var × ℚ × ℚ) (ck : ℝ) => ck * val p.1) es c).sum := by
  induction h with
  | nil => exact ⟨trivial, rfl⟩
  | @cons p ck es c hp _ ih =>
    have ih := ih fun e he => hok e (List.mem_cons_of_mem _ he)
    have e0 : lpPoint vs val (idx p.1) = val p.1 := lpPoint_idx (hok p List.mem_cons_self)
    have e1 : (fun k => (ck :: c).getD (k + 1) 0) = fun k => c.getD k 0 := by
      funext k
      simp
    constructor
    · show ((p.2.1 : ℝ) ≤ (ck :: c).getD 0 0 ∧ (ck :: c).getD 0 0 ≤ (p.2.2 : ℝ)) ∧
        EnclRow (es.map fun e => (idx e.1, e.2.1, e.2.2)) (fun k => (ck :: c).getD (k + 1) 0)
      rw [e1]
      exact ⟨by simpa using hp, ih.1⟩
    · show (ck :: c).getD 0 0 * lpPoint vs val (idx p.1) +
        linA (es.map fun e => (idx e.1, e.2.1, e.2.2)) (fun k => (ck :: c).getD (k + 1) 0)
          (lpPoint vs val) = _
      rw [e1, ih.2, e0, List.zipWith_cons_cons, List.sum_cons]
      simp

/-- A row that holds gives a row of realfp that holds at the point. -/
theorem toIRow_holds {vs : List Tame.Var} {val : Tame.Var → ℝ} {idx : Tame.Var → ℕ}
    {r : Tame.SRow} (hok : ∀ e ∈ r.es, vs[idx e.1]? = some e.1) (h : SRow.Holds r val) :
    (Tame.SRow.toIRow idx r).Holds (lpPoint vs val) := by
  obtain ⟨c, β, hc, h1, h2, hx⟩ := h
  have a := toIRow_aux (val := val) hok hc
  refine ⟨fun k => c.getD k 0, β, a.1, h1, h2, ?_⟩
  show if r.eq = true then
      linA (r.es.map fun e => (idx e.1, e.2.1, e.2.2)) (fun k => c.getD k 0) (lpPoint vs val) = β
    else
      linA (r.es.map fun e => (idx e.1, e.2.1, e.2.2)) (fun k => c.getD k 0) (lpPoint vs val) ≤ β
  rw [a.2]
  exact hx

theorem rowsOK_spec {vs : List Tame.Var} {idx : Tame.Var → ℕ} {rs : List Tame.SRow}
    (h : Tame.rowsOK vs.toArray idx rs = true) :
    ∀ r ∈ rs, ∀ e ∈ r.es, vs[idx e.1]? = some e.1 := by
  intro r hr e he
  unfold Tame.rowsOK at h
  rw [List.all_eq_true] at h
  have h1 := h r hr
  rw [List.all_eq_true] at h1
  simpa using h1 e he

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)}

/-- The values of the variables are in their bounds. -/
theorem varBox_holds (hc : lpCond L g h V E) (ht : lpTau V E) (cV : contravening V) :
    ∀ v ∈ Tame.lpVars L, ((Tame.varBox v).1 : ℝ) ≤ lpVal g h V E v ∧
      lpVal g h V E v ≤ ((Tame.varBox v).2 : ℝ) := by
  intro v hv
  have p := piHi_gt
  have s := sol0_bounds
  have c := c1_bounds
  have hsub := hc.1.2.2.2.1
  simp only [Tame.lpVars, List.mem_append] at hv
  rcases hv with (hv | hv) | hv
  · obtain ⟨i, hi, hv⟩ := List.mem_flatMap.1 hv
    have hV := lpCond_elem hc hi
    have h1 := yn_lo hsub hV
    have h2 := yn_hi hsub hV
    have h3 := ln_lo hsub hV
    have h4 := ln_hi hsub hV
    have h5 := rho_lo hsub hV
    have h6 := rho_hi hsub hV
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp only [Tame.varBox, lpVal] <;> push_cast <;>
      constructor <;> linarith
  · obtain ⟨d, hd, hv⟩ := List.mem_flatMap.1 hv
    have hD := lpCond_dartB hc hd
    have hlp := hc.1
    have h1 := ye_lo hlp hD
    have h2 := azim_lo hlp hD
    have h3 := azim_hi hlp hD
    have h4 := rhazim_lo hlp hD
    have h5 := rhazim_hi hlp hD
    have h6 : yeFan (g d) ≤ ynFan (g d).1 + ynFan (g d).2 := dist_le_norm_add_norm _ _
    have h7 := yn_hi hsub (dart_V hlp hD).1
    have h8 := yn_hi hsub (dart_V hlp hD).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp only [Tame.varBox, lpVal] <;> push_cast <;>
      constructor <;> linarith
  · obtain ⟨l, hl, hv⟩ := List.mem_flatMap.1 hv
    match l, hl, hv with
    | [], _, hv => simp [Tame.faceVars] at hv
    | [_], _, hv => simp [Tame.faceVars] at hv
    | a :: b :: t, hl, hv =>
      obtain ⟨-, hf, -, -⟩ := lpCond_face_sum hc hl (azimDart V E)
      have h1 := sol_lo (V := V) (E := E) ((hypermapOfFan V E).face (g (a, b)))
      have h2 := sol_hi hc.1 hf
      have h3 := tau_lo (V := V) (E := E) ((hypermapOfFan V E).face (g (a, b)))
      have h4 := tau_hi hc.1 ht cV hf
      have htgt : tgt = ((Tame.tgtQ : ℚ) : ℝ) := by
        unfold tgt Tame.tgtQ
        push_cast
        norm_num
      rw [htgt] at h4
      simp only [Tame.faceVars, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp only [Tame.varBox, lpVal] <;> push_cast <;>
        constructor <;> linarith

/-- Rows that hold at a contravening packing cannot pass the check: the linear program of a
case that passes `Tame.leafCheck` is impossible. -/
theorem false_of_leafCheck (hc : lpCond L g h V E) (ht : lpTau V E) (cV : contravening V)
    {rs : List Tame.SRow} (hrs : ∀ r ∈ rs, SRow.Holds r (lpVal g h V E)) {y : FloatArray}
    (hy : Tame.leafCheck L rs y = true) : False := by
  have hy : Tame.leafCheckV (Tame.lpVars L) (Tame.varIndex (Tame.lpVars L)) rs y = true := hy
  unfold Tame.leafCheckV at hy
  rw [Bool.and_eq_true] at hy
  obtain ⟨hok, hchk⟩ := hy
  have hok := rowsOK_spec hok
  unfold Tame.mkLPv at hchk
  refine IntLP.false_of_checkInf_ofRows hchk (lpPoint (Tame.lpVars L) (lpVal g h V E)) ?_ ?_
  · intro j hj
    have hv := varBox_holds hc ht cV _ (List.getElem_mem hj)
    have e : lpPoint (Tame.lpVars L) (lpVal g h V E) j = lpVal g h V E (Tame.lpVars L)[j] := by
      unfold lpPoint
      rw [List.getElem?_eq_getElem hj]
    rw [e]
    simpa [hj] using hv
  · intro r hr
    rw [List.mem_toArray, List.mem_map] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    exact toIRow_holds (hok r hr) (hrs r hr)

end Kepler.Sample
