/-
Sample port, stage 47 of `restricted_hypermaps_are_planegraphs_v4`: the end of the proof.

A Moebius contour of the hypermap of a good list (`MoebiusList`, with indices) is a Moebius
contour in the sense of `Hypermap.Moeb`, so that there is none if the hypermap is planar
(`planar_no_moeb`, `lemmaLIPYTUI`).  This is `NoMoebius`, the last hypothesis of the chain of
reductions (`reduction_AG`).

* `moebius_decomp`: the contour as `x :: (A ++ y :: (B ++ [b]))`;
* `no_moebius`: `NoMoebius` for a good list;
* `restricted_hypermaps_are_planegraphs`: `restricted_hypermaps_are_planegraphs_v4`
  (`tame/reduction4.hl`), with no hypothesis.
-/
import KeplerSample.MoebPlanar
import KeplerSample.Moebius

namespace Kepler.Sample
open Function Set

theorem moebius_decomp {γ : Type} {g : List γ} {i j : ℕ} {x y a b : γ} (hi : 0 < i)
    (hij : i ≤ j) (hj : j + 1 < g.length) (hx : g[0]? = some x) (hy : g[i]? = some y)
    (hja : g[j]? = some a) (hl : g.getLast? = some b) :
    ∃ A B, g = x :: (A ++ y :: (B ++ [b])) ∧ a ∈ y :: B := by
  have hg : g.take i ++ g.drop i = g := List.take_append_drop i g
  have hlen : (g.take i).length = i := by
    rw [List.length_take]
    omega
  have hSlen : (g.drop i).length = g.length - i := List.length_drop
  have hS0 : (g.drop i)[0]? = some y := by
    rw [List.getElem?_drop, Nat.add_zero]
    exact hy
  obtain ⟨P, hP⟩ : ∃ P, P = g.take i := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = g.drop i := ⟨_, rfl⟩
  rw [← hP] at hg hlen
  rw [← hS] at hg hSlen hS0
  cases P with
  | nil =>
    simp at hlen
    omega
  | cons x' A =>
    have e1 : x' = x := by
      rw [← hg] at hx
      simpa using hx
    cases S with
    | nil =>
      simp at hSlen
      omega
    | cons y' S' =>
      have e2 : y' = y := by simpa using hS0
      rcases List.eq_nil_or_concat S' with h | ⟨B, b', h⟩
      · rw [h] at hSlen
        simp at hSlen
        omega
      · rw [List.concat_eq_append] at h
        have hgl : g = (x' :: A ++ y' :: B) ++ [b'] := by
          rw [← hg, h]
          simp
        have e3 : b' = b := by
          rw [hgl, List.getLast?_concat] at hl
          exact Option.some.inj hl
        rw [e1] at hg hlen
        rw [e2] at hg
        rw [h, e3] at hg
        have hg2 : g = (x :: A) ++ ((y :: B) ++ [b]) := hg.symm
        have hlen' : A.length + 1 = i := hlen
        have glen : g.length = i + (B.length + 2) := by
          rw [hg2]
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        refine ⟨A, B, hg2, ?_⟩
        have h6 := get_app (x :: A) ((y :: B) ++ [b]) (j - i)
        rw [hlen, show i + (j - i) = j by omega, ← hg2, hja] at h6
        rw [List.getElem?_append_left (by
          simp only [List.length_cons]
          omega)] at h6
        exact List.mem_of_getElem? h6.symm

variable {L : List (List ℕ)}

/-- `NoMoebius` for a good list: `lemmaLIPYTUI` for the hypermap of the list. -/
theorem no_moebius (hg : GoodList L) : NoMoebius L := by
  rintro hpl g ⟨hc, hnd, i, j, x, y, hi, hij, hj, hx, hy, hjx, hl⟩
  obtain ⟨A, B, rfl, hmem⟩ := moebius_decomp hi hij hj hx hy hjx hl
  obtain ⟨-, -, hnode, hface⟩ := good_elms hg
  have hd : ∀ v ∈ x :: (A ++ y :: (B ++ [nList L y])), v ∈ dartsOfList L := hc.1
  refine planar_no_moeb (hypermapOfList L) hpl x A y B (nList L y) ⟨hnd, ?_, ?_, ?_⟩
  · refine adjL_mono_mem ?_ (contour_adj hc)
    intro u v hu hv huv
    rcases huv with h | h
    · left
      rw [hface, res_mem (hd u hu)]
      exact h
    · right
      rw [hnode, res_mem (hd v hv), h]
      exact (n_nu hg (hd u hu)).symm
  · rw [hnode, res_mem (hd x (by simp))]
    exact hmem
  · rw [hnode, res_mem (hd y (by simp))]

/-- `restricted_hypermaps_are_planegraphs_v4` (`tame/reduction4.hl`): the hypermap of a good
list with good nodes that is restricted is the hypermap of a plane graph of the enumeration. -/
theorem restricted_hypermaps_are_planegraphs : RestrictedHypermapsArePlanegraphs :=
  reduction_AG fun _ hg _ => no_moebius hg

end Kepler.Sample
