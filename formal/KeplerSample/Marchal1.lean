/-
Port of Flyspeck `text_formalization/packing/marchal1.hl` (all 17 theorems of the file), with
the definitions it uses from `general/sphere.hl`, `packing/pack_defs.hl` and `packing/pack1.hl`.

The definitions and the two theorems [XNHPWAB1] and [XNHPWAB4] of `packing/Rogers.hl`, which the
lemmas `OMEGA_LIST_1_EXPLICIT`, ... use, are in `Xnhpwab.lean`.
-/
import KeplerSample.Xnhpwab

namespace Kepler.Sample.Marchal1
open Set Metric Kepler.Sample.Xnhpwab

/-! ### Definitions -/

/-- `saturated`. -/
def Saturated (S : Set Space) : Prop := ∀ x, ∃ y ∈ S, dist x y < 2

/-! ### `truncate_simplex` -/

theorem TRUNCATE_SIMPLEX_GENERAL_0 (xl : List Space) (h : xl ≠ []) :
    truncateSimplex 0 xl = [xl.headI] := by
  cases xl with
  | nil => exact absurd rfl h
  | cons a l => rw [truncateSimplex_eq_take] <;> simp

theorem TRUNCATE_SIMPLEX_EXPLICIT_0 (u0 u1 u2 u3 : Space) :
    truncateSimplex 0 [u0] = [u0] ∧ truncateSimplex 0 [u0, u1] = [u0] ∧
      truncateSimplex 0 [u0, u1, u2] = [u0] ∧ truncateSimplex 0 [u0, u1, u2, u3] = [u0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [truncateSimplex_eq_take] <;> simp)

theorem TRUNCATE_SIMPLEX_GENERAL_1 (ul vl : List Space) (a b : Space) (h : ul = [a, b] ++ vl) :
    truncateSimplex 1 ul = [a, b] := by
  subst h; rw [truncateSimplex_eq_take] <;> simp

theorem TRUNCATE_SIMPLEX_EXPLICIT_1 (a b c d : Space) :
    truncateSimplex 1 [a, b] = [a, b] ∧ truncateSimplex 1 [a, b, c] = [a, b] ∧
      truncateSimplex 1 [a, b, c, d] = [a, b] := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [truncateSimplex_eq_take] <;> simp)

theorem TRUNCATE_SIMPLEX_GENERAL_2 (a b c : Space) (ul vl : List Space)
    (h : ul = [a, b, c] ++ vl) : truncateSimplex 2 ul = [a, b, c] := by
  subst h; rw [truncateSimplex_eq_take] <;> simp

theorem TRUNCATE_SIMPLEX_EXPLICIT_2 (a b c d : Space) :
    truncateSimplex 2 [a, b, c] = [a, b, c] ∧ truncateSimplex 2 [a, b, c, d] = [a, b, c] := by
  refine ⟨?_, ?_⟩ <;> (rw [truncateSimplex_eq_take] <;> simp)

theorem TRUNCATE_SIMPLEX_EXPLICIT_3 (a b c d : Space) :
    truncateSimplex 3 [a, b, c, d] = [a, b, c, d] := by
  rw [truncateSimplex_eq_take] <;> simp

/-! ### `omega_list` -/

theorem OMEGA_LIST_TRUNCATE_1 (V : Set Space) (u0 u1 u2 u3 : Space) :
    omegaListN V [u0, u1, u2, u3] 1 = omegaList V [u0, u1] := by
  show closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2, u3])) u0 =
    closestPoint (voronoiList V (truncateSimplex 1 [u0, u1])) u0
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).1]

theorem OMEGA_LIST_TRUNCATE_2 (V : Set Space) (u0 u1 u2 u3 : Space) :
    omegaListN V [u0, u1, u2, u3] 2 = omegaList V [u0, u1, u2] := by
  show closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2, u3]))
      (closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2, u3])) u0) =
    closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2]))
      (closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2])) u0)
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.1,
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).1, (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]

theorem _root_.Kepler.Sample.Xnhpwab.BarV.of_prefix {V : Set Space} {k r : ℕ} {ul vl : List Space} (h : BarV V k ul)
    (hp : vl <+: ul) (hl : vl.length = r + 1) : BarV V r vl :=
  ⟨hl, fun wl hw hpos => h.2 wl (hw.trans hp) hpos⟩

theorem OMEGA_LIST_0_EXPLICIT (a b c d : Space) (V : Set Space) (ul : List Space)
    (_hs : Saturated V) (_hp : Packing V) (_hb : BarV V 3 ul) (_hh : hl ul < Real.sqrt 2)
    (hul : ul = [a, b, c, d]) : omegaListN V ul 0 = a := by
  subst hul; rfl

theorem OMEGA_LIST_1_EXPLICIT (a b c d : Space) (V : Set Space) (ul : List Space)
    (_hs : Saturated V) (hp : Packing V) (hb : BarV V 3 ul) (hh : hl ul < Real.sqrt 2)
    (hul : ul = [a, b, c, d]) : omegaListN V ul 1 = circumcenter {a, b} := by
  subst hul
  have hset : ({a, b} : Set Space) = {v | v ∈ [a, b]} := by ext; simp
  have hlt := XNHPWAB4 V _ 3 hp hb hh 1 3 (by norm_num) le_rfl
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 a b c d).2.2, TRUNCATE_SIMPLEX_EXPLICIT_3] at hlt
  rw [OMEGA_LIST_TRUNCATE_1, hset]
  exact XNHPWAB1 V [a, b] 1 hp (hb.of_prefix ⟨[c, d], rfl⟩ rfl) (hlt.trans hh)

theorem OMEGA_LIST_2_EXPLICIT (a b c d : Space) (V : Set Space) (ul : List Space)
    (_hs : Saturated V) (hp : Packing V) (hb : BarV V 3 ul) (hh : hl ul < Real.sqrt 2)
    (hul : ul = [a, b, c, d]) : omegaListN V ul 2 = circumcenter {a, b, c} := by
  subst hul
  have hset : ({a, b, c} : Set Space) = {v | v ∈ [a, b, c]} := by ext; simp
  have hlt := XNHPWAB4 V _ 3 hp hb hh 2 3 (by norm_num) le_rfl
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 a b c d).2, TRUNCATE_SIMPLEX_EXPLICIT_3] at hlt
  rw [OMEGA_LIST_TRUNCATE_2, hset]
  exact XNHPWAB1 V [a, b, c] 2 hp (hb.of_prefix ⟨[d], rfl⟩ rfl) (hlt.trans hh)

theorem OMEGA_LIST_3_EXPLICIT (a b c d : Space) (V : Set Space) (ul : List Space)
    (_hs : Saturated V) (hp : Packing V) (hb : BarV V 3 ul) (hh : hl ul < Real.sqrt 2)
    (hul : ul = [a, b, c, d]) : omegaListN V ul 3 = circumcenter {a, b, c, d} := by
  subst hul
  have hset : ({a, b, c, d} : Set Space) = {v | v ∈ [a, b, c, d]} := by ext; simp
  rw [hset]
  exact XNHPWAB1 V [a, b, c, d] 3 hp hb hh

/-! ### Other lemmas -/

theorem BARV_3_EXPLICIT (V : Set Space) (vl : List Space) (h : BarV V 3 vl) :
    ∃ u0 u1 u2 u3, vl = [u0, u1, u2, u3] := by
  have h1 := h.1
  rcases vl with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  all_goals first | exact ⟨_, _, _, _, rfl⟩ | (exfalso; simp at h1)

theorem AFF_DIM_LE_LENGTH (xl : List Space) (n : ℕ) (h : xl.length = n) :
    affDim {v | v ∈ xl} < n := by
  subst h
  unfold affDim
  split_ifs with h0
  · have := Int.natCast_nonneg xl.length
    omega
  · have hne : xl ≠ [] := by rintro rfl; exact h0 (by simp)
    have hpos : 0 < xl.length := List.length_pos_iff.2 hne
    have := finrank_vectorSpan_range_le ℝ xl.get (n := xl.length - 1) (by simp; omega)
    rw [Set.range_list_get] at this
    omega

theorem CONVEX_HULL_SUBSET {E : Type*} [AddCommGroup E] [Module ℝ E] (S S' : Set E)
    (h : S ⊆ S') : convexHull ℝ S ⊆ convexHull ℝ S' :=
  convexHull_mono h

theorem BALL_CONVEX_HULL_LEMMA {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (s : E) (r : ℝ) (x : E) (h : ∀ x ∈ S, dist s x < r) (hx : x ∈ convexHull ℝ S) :
    dist s x < r :=
  mem_ball'.1 (convexHull_min (fun y hy => mem_ball'.2 (h y hy)) (convex_ball s r) hx)

end Kepler.Sample.Marchal1
