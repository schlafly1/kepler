/-
Sample port, stage 17 of `restricted_hypermaps_are_planegraphs_v4`: `splitFace` keeps a weak
form of the invariant of the enumeration.

`Tame.WInv` is `Tame.Inv` without the bound `3 ≤` on the length of a face and without the
symmetry of the edges.  `Tame.splitFace_weak` is `Tame.splitFace_spec` for it; the proof is
the part of the proof of `Tame.splitFace_spec` on the faces at a vertex.  It takes the place of
`all_uniq_faceListAt`, `mem_faceListAt`, `splitFace_props` and `good_faces_transform_lemma` of
`tame/reduction3.hl`.
-/
import TameProofs.Split

namespace Tame

/-- A weak form of the invariant of the enumeration. -/
structure WInv (g : Graph) : Prop where
  /-- The vertices of a face are distinct. -/
  nodup : ∀ f ∈ g.faces, f.vertices.Nodup
  /-- There is a list of faces for each vertex. -/
  len : g.faceListAt.length = g.countVertices
  /-- The faces at a vertex are the faces that contain it, with multiplicity. -/
  facesAt : ∀ v, v < g.countVertices →
    (g.facesAt v).Perm (g.faces.filter (fun f => decide (v ∈ f.vertices)))
  /-- The vertices of the faces are vertices of the graph. -/
  subset : ∀ f ∈ g.faces, ∀ v ∈ f.vertices, v < g.countVertices

theorem Inv.weak {g : Graph} (hi : Inv g) : WInv g :=
  ⟨fun f hf => (hi.faces_ok f hf).2, hi.len, hi.facesAt, hi.subset⟩

theorem splitFace_weak {g : Graph} (hi : WInv g) {f : Face} (hf : f ∈ g.faces)
    {u w : Nat} {l m : List Nat} (hr : Rot f.vertices (u :: l ++ w :: m)) (k : Nat) :
    ∃ f₁ f₂ g', splitFace g u w f (upt g.countVertices (g.countVertices + k)) = (f₁, f₂, g') ∧
      f₁.vertices = (upt g.countVertices (g.countVertices + k)).reverse ++ ([u] ++ l ++ [w]) ∧
      f₂.vertices = w :: m ++ u :: upt g.countVertices (g.countVertices + k) ∧
      g'.faces = replace f [f₂] g.faces ++ [f₁] ∧
      g'.countVertices = g.countVertices + k ∧ WInv g' := by
  have hn := hi.nodup f hf
  generalize hws : upt g.countVertices (g.countVertices + k) = ws
  have hws' : ws = List.range' g.countVertices k := by rw [← hws, upt_eq]
  have hnew : ∀ x ∈ ws, g.countVertices ≤ x := fun x hx => by
    rw [hws', List.mem_range'_1] at hx; exact hx.1
  have hnew2 : ∀ x ∈ ws, x < g.countVertices + k := fun x hx => by
    rw [hws', List.mem_range'_1] at hx; exact hx.2
  have hnew3 : ∀ x, g.countVertices ≤ x → x < g.countVertices + k → x ∈ ws := fun x h1 h2 => by
    rw [hws', List.mem_range'_1]; exact ⟨h1, h2⟩
  have hwsn : ws.Nodup := by rw [hws']; exact List.nodup_range'
  have hwsr : ws.reverse.Nodup := (List.reverse_perm ws).nodup_iff.2 hwsn
  have hwsl : ws.length = k := by rw [hws']; simp
  have hK : (u :: l ++ w :: m).Nodup := hr.nodup hn
  have hr2 : Rot f.vertices (w :: m ++ u :: l) :=
    hr.trans (by simpa using rot_append (u :: l) (w :: m))
  have hb1 : between f.vertices u w = l := between_of_rot hn hr
  have hb2 : between f.vertices w u = m := between_of_rot hn hr2
  have hold : ∀ x ∈ u :: l ++ w :: m, x < g.countVertices := fun x hx =>
    hi.subset f hf x (hr.mem_iff.2 hx)
  obtain ⟨f₁, hf1⟩ : ∃ f₁, f₁ = splitF1 u w l ws := ⟨_, rfl⟩
  obtain ⟨f₂, hf2⟩ : ∃ f₂, f₂ = splitF2 u w m ws := ⟨_, rfl⟩
  have key := splitFace_eq g u w f ws l m hb1 hb2
  rw [← hf1, ← hf2] at key
  generalize hg' : (⟨replace f [f₂] g.faces ++ [f₁], g.countVertices + ws.length,
        replacefacesAt [w] f [f₁, f₂] (replacefacesAt [u] f [f₂, f₁]
          (replacefacesAt m f [f₂] (replacefacesAt l f [f₁] g.faceListAt))) ++
          List.replicate ws.length [f₁, f₂],
        g.heights ++ heightsNewVertices (g.heights.getD u 0) (g.heights.getD w 0) ws.length⟩
        : Graph) = g' at key
  have hfaces : g'.faces = replace f [f₂] g.faces ++ [f₁] := by rw [← hg']
  have hcount : g'.countVertices = g.countVertices + k := by rw [← hg', hwsl]
  have hFs : g'.faceListAt = replacefacesAt [w] f [f₁, f₂] (replacefacesAt [u] f [f₂, f₁]
      (replacefacesAt m f [f₂] (replacefacesAt l f [f₁] g.faceListAt))) ++
      List.replicate k [f₁, f₂] := by rw [← hg', hwsl]
  clear hg'
  have hv1e : f₁.vertices = ws.reverse ++ ([u] ++ l ++ [w]) := by rw [hf1]; rfl
  have hv2e : f₂.vertices = [w] ++ m ++ [u] ++ ws := by rw [hf2]; rfl
  have hv1 : ∀ x, x ∈ f₁.vertices ↔ (x ∈ ws ∨ x = u ∨ x ∈ l ∨ x = w) := by
    intro x; rw [hv1e]; simp [or_assoc]
  have hv2 : ∀ x, x ∈ f₂.vertices ↔ (x = w ∨ x ∈ m ∨ x = u ∨ x ∈ ws) := by
    intro x; rw [hv2e]; simp [or_assoc]
  have hvf : ∀ x, x ∈ f.vertices ↔ (x = u ∨ x ∈ l ∨ x = w ∨ x ∈ m) := by
    intro x; rw [hr.mem_iff]; simp [or_assoc]
  have hn1 : f₁.vertices.Nodup := by rw [hv1e]; exact split_nodup1 hK hwsr hold hnew
  have hn2 : f₂.vertices.Nodup := by rw [hv2e]; exact split_nodup2 hK hwsn hold hnew
  have hmem : ∀ f' ∈ g'.faces, f' = f₁ ∨ f' = f₂ ∨ f' ∈ g.faces := by
    intro f' h
    rw [hfaces] at h
    rcases List.mem_append.1 h with e | e
    · rcases mem_replace e with e' | e'
      · exact Or.inr (Or.inl (by simpa using e'))
      · exact Or.inr (Or.inr e')
    · exact Or.inl (by simpa using e)
  have hm1 : f₁ ∈ g'.faces := by rw [hfaces]; simp
  have hm2 : f₂ ∈ g'.faces := by
    rw [hfaces]; exact List.mem_append_left _ (mem_replace_of_mem hf (by simp))
  have hmold : ∀ f' ∈ g.faces, f' ≠ f → f' ∈ g'.faces := fun f' h hne => by
    rw [hfaces]; exact List.mem_append_left _ (mem_replace_of_ne h hne)
  have hlen : (replacefacesAt [w] f [f₁, f₂] (replacefacesAt [u] f [f₂, f₁]
      (replacefacesAt m f [f₂] (replacefacesAt l f [f₁] g.faceListAt)))).length =
      g.countVertices := by
    simp [replacefacesAt, mapAt_length, hi.len]
  refine ⟨f₁, f₂, g', key, hv1e, ?_, hfaces, hcount, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hv2e]; simp
  · -- nodup
    intro f' h
    rcases hmem f' h with rfl | rfl | e
    · exact hn1
    · exact hn2
    · exact hi.nodup f' e
  · -- len
    rw [hFs, hcount, List.length_append, hlen, List.length_replicate]
  · -- facesAt
    intro v hv
    rw [hcount] at hv
    have hc := split_mem_cases hK hold hnew v
    by_cases hvn : v < g.countVertices
    · have hF := hi.facesAt v hvn
      have hlenl : l.Nodup := by list_tac
      have hlenm : m.Nodup := by list_tac
      have hat : g'.facesAt v =
          if v ∈ l then replace f [f₁] (g.facesAt v)
          else if v ∈ m then replace f [f₂] (g.facesAt v)
          else if v = u then replace f [f₂, f₁] (g.facesAt v)
          else if v = w then replace f [f₁, f₂] (g.facesAt v)
          else g.facesAt v := by
        unfold Graph.facesAt
        rw [hFs, getD_append_left' _ _ _ (by rw [hlen]; exact hvn)]
        simp only [replacefacesAt]
        rw [mapAt_getD _ _ [w] _ v (by simp) (by simp [mapAt_length, hi.len, hvn]),
          mapAt_getD _ _ [u] _ v (by simp) (by simp [mapAt_length, hi.len, hvn]),
          mapAt_getD _ _ m _ v hlenm (by simp [mapAt_length, hi.len, hvn]),
          mapAt_getD _ _ l _ v hlenl (by simp [hi.len, hvn])]
        by_cases a1 : v ∈ l
        · obtain ⟨b2, b3, b4, _⟩ := hc.1 a1
          simp [a1, b2, b3, b4]
        · by_cases a2 : v ∈ m
          · obtain ⟨_, b3, b4, _⟩ := hc.2.1 a2
            simp [a1, a2, b3, b4]
          · by_cases a3 : v = u
            · obtain ⟨_, _, b4, _⟩ := hc.2.2.1 a3
              subst a3
              simp [a1, a2, b4]
            · by_cases a4 : v = w
              · subst a4
                simp [a1, a2, a3]
              · simp [a1, a2, a3, a4]
      rw [hat, hfaces]
      have hnws : v ∉ ws := fun h => by have := hnew v h; omega
      by_cases a1 : v ∈ l
      · obtain ⟨b2, b3, b4, _⟩ := hc.1 a1
        rw [ite_eq_left a1]
        refine split_facesAt_perm hf hF (by simp [hvf, a1]) ?_
        simp [List.filter_cons, hv1, hv2, a1, b2, b3, b4, hnws]
      · by_cases a2 : v ∈ m
        · obtain ⟨_, b3, b4, _⟩ := hc.2.1 a2
          rw [ite_eq_right a1, ite_eq_left a2]
          refine split_facesAt_perm hf hF (by simp [hvf, a2]) ?_
          simp [List.filter_cons, hv1, hv2, a1, a2, b3, b4, hnws]
        · by_cases a3 : v = u
          · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_left a3]
            refine split_facesAt_perm hf hF (by simp [hvf, a3]) ?_
            have e1 : decide (v ∈ f₁.vertices) = true := by simp [hv1, a3]
            have e2 : decide (v ∈ f₂.vertices) = true := by simp [hv2, a3]
            simp only [List.filter_cons, List.filter_nil, e1, e2, ite_true]
            exact List.Perm.refl _
          · by_cases a4 : v = w
            · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right a3, ite_eq_left a4]
              refine split_facesAt_perm hf hF (by simp [hvf, a4]) ?_
              have e1 : decide (v ∈ f₁.vertices) = true := by simp [hv1, a4]
              have e2 : decide (v ∈ f₂.vertices) = true := by simp [hv2, a4]
              simp only [List.filter_cons, List.filter_nil, e1, e2, ite_true]
              exact List.Perm.swap _ _ _
            · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right a3, ite_eq_right a4]
              exact split_facesAt_perm_neg hf hF (by simp [hvf, a1, a2, a3, a4])
                (by simp [hv1, a1, a3, a4, hnws]) (by simp [hv2, a2, a3, a4, hnws])
    · have hvn' : g.countVertices ≤ v := by omega
      have hvw := hnew3 v hvn' hv
      have hat : g'.facesAt v = [f₁, f₂] := by
        unfold Graph.facesAt
        rw [hFs]
        exact getD_append_replicate _ _ _ _ (by rw [hlen]; exact hvn') (by rw [hlen]; exact hv)
      rw [hat, hfaces, List.filter_append]
      refine List.Perm.symm (((filter_replace_perm _ [f₂] hf).append_right _).trans ?_)
      have hE : (g.faces.erase f).filter (fun f => decide (v ∈ f.vertices)) = [] := by
        refine List.filter_eq_nil_iff.2 (fun f' hf' => ?_)
        have := hi.subset f' (List.mem_of_mem_erase hf') v
        simp only [decide_eq_true_eq]
        intro h
        have := this h
        omega
      have e1 : decide (v ∈ f₁.vertices) = true := by simp [hv1, hvw]
      have e2 : decide (v ∈ f₂.vertices) = true := by simp [hv2, hvw]
      rw [hE]
      simp only [List.filter_cons, List.filter_nil, e1, e2, if_true, List.append_nil]
      exact List.Perm.swap _ _ _
  · -- subset
    intro f' h x hx
    rw [hcount]
    rcases hmem f' h with rfl | rfl | e
    · rcases (hv1 x).1 hx with h | h | h | h
      · exact hnew2 x h
      · have := hold x (by simp [h]); omega
      · have := hold x (by simp [h]); omega
      · have := hold x (by simp [h]); omega
    · rcases (hv2 x).1 hx with h | h | h | h
      · have := hold x (by simp [h]); omega
      · have := hold x (by simp [h]); omega
      · have := hold x (by simp [h]); omega
      · exact hnew2 x h
    · have := hi.subset f' e x hx; omega

end Tame
