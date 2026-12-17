/-
Sample port, stage 2 of `restricted_hypermaps_are_planegraphs_v4`: `generatePolygon_mono`
(`tame/reduction1.hl`): a graph made by `generatePolygon` from a nonfinal face has more final
faces.

With `makeFaceFinal_mono`, `splitFace_finals`, `subdivFace0_alt_finals`.  In Lean `subdivFace`
is total, so the conditions on the enumerator are not needed.
-/
import TameProofs.Mono
import TameProofs.Replace

namespace Tame

/-- `makeFaceFinal_mono`. -/
theorem makeFaceFinal_mono {g : Graph} {f : Face} (hf : f ∈ g.faces) (hn : f.final = false) :
    g.finals.length < (makeFaceFinal f g).finals.length := by
  have h := (filter_replace_perm (fun f => f.final) [f.setFinal] hf).length_eq
  rw [filter_erase_of_neg hn] at h
  simp only [Graph.finals, makeFaceFinal, makeFaceFinalFaceList]
  rw [h]
  simp [Face.setFinal]

/-- `splitFace_finals`. -/
theorem splitFace_finals (g : Graph) (u v : Nat) {f : Face} (hn : f.final = false)
    (ws : List Nat) : (splitFace g u v f ws).2.2.finals = g.finals := by
  simp only [splitFace, Graph.finals, List.filter_append]
  rw [filter_final_replace hn (by simp [split_face])]
  simp [split_face]

theorem splitFace_snd_mem (g : Graph) (u v : Nat) {f : Face} (hf : f ∈ g.faces)
    (ws : List Nat) : (splitFace g u v f ws).2.1 ∈ (splitFace g u v f ws).2.2.faces := by
  simp only [splitFace]
  exact List.mem_append_left _ (mem_replace_of_mem hf (by simp))

/-- `subdivFace0_alt_finals` with `makeFaceFinal_mono`. -/
theorem subdivFace'_mono : ∀ (vos : List (Option Nat)) (g : Graph) (f : Face) (u n : Nat),
    f ∈ g.faces → f.final = false → g.finals.length < (subdivFace' g f u n vos).finals.length := by
  intro vos
  induction vos with
  | nil => intro g f u n hf hn; exact makeFaceFinal_mono hf hn
  | cons vo vos ih =>
    intro g f u n hf hn
    cases vo with
    | none => exact ih g f u (n + 1) hf hn
    | some v =>
      simp only [subdivFace']
      split
      · exact ih g f v 0 hf hn
      · have := ih _ _ v 0 (splitFace_snd_mem g u v hf (upt g.countVertices (g.countVertices + n)))
          (splitFace_snd_nonfinal g u v f _)
        rwa [splitFace_finals g u v hn] at this

/-- `generatePolygon_mono`. -/
theorem generatePolygon_mono {i v : Nat} {g g' : Graph} (hnf : g.nonFinals ≠ [])
    (h : g' ∈ generatePolygon i v (minimalFace g.nonFinals) g) :
    g.finals.length < g'.finals.length := by
  obtain ⟨is, _, _, rfl⟩ := generatePolygon_cases h
  have hm := minimalFace_mem hnf
  exact subdivFace'_mono _ g _ _ 0 (nonFinals_mem hm) (nonFinals_final hm)

end Tame
