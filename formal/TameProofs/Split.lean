/-
Splitting a face and making a face final preserve the invariant.
-/
import TameProofs.Cyclic
import TameProofs.Replace
import TameProofs.LowerBound

namespace Tame

macro "list_tac" : tactic =>
  `(tactic| ((try simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
      List.mem_reverse, List.mem_singleton, List.nodup_nil, List.not_mem_nil] at *) <;> grind))

theorem face_edge_congr {f f' : Face} (h : f.vertices = f'.vertices) (a b : Nat) :
    f.Edge a b ↔ f'.Edge a b := by
  simp [Face.Edge, nextVertex, h]

theorem upt_eq (n k : Nat) : upt n (n + k) = List.range' n k := by simp [upt]

/-! ### Making a face final -/

theorem makeFaceFinal_spec {g : Graph} (hi : Inv g) {f : Face} (hf : f ∈ g.faces)
    (hfin : f.final = false) :
    Inv (makeFaceFinal f g) ∧
      listSum (makeFaceFinal f g).finals (fun f => squanderFace f.vertices.length) =
        listSum g.finals (fun f => squanderFace f.vertices.length) +
          squanderFace f.vertices.length := by
  have hfaces : (makeFaceFinal f g).faces = replace f [f.setFinal] g.faces := rfl
  have hcount : (makeFaceFinal f g).countVertices = g.countVertices := rfl
  have hat : ∀ v, v < g.countVertices →
      (makeFaceFinal f g).facesAt v = replace f [f.setFinal] (g.facesAt v) := by
    intro v hv
    have hv' : v < g.faceListAt.length := hi.len ▸ hv
    simp [makeFaceFinal, Graph.facesAt, makeFaceFinalFaceList, List.getD_eq_getElem?_getD, hv']
  have hvert : f.setFinal.vertices = f.vertices := rfl
  have hmem : ∀ f' ∈ (makeFaceFinal f g).faces, f' = f.setFinal ∨ f' ∈ g.faces := by
    intro f' h
    rw [hfaces] at h
    rcases mem_replace h with e | e
    · exact Or.inl (by simpa using e)
    · exact Or.inr e
  have hsf : f.setFinal ∈ (makeFaceFinal f g).faces := by
    rw [hfaces]
    exact mem_replace_of_mem hf (by simp)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f' h
    rcases hmem f' h with rfl | e
    · exact hi.faces_ok f hf
    · exact hi.faces_ok f' e
  · simp [makeFaceFinal, hi.len]
  · intro v hv
    rw [hcount] at hv
    rw [hat v hv, hfaces]
    by_cases hvf : v ∈ f.vertices
    · have hP : (fun f : Face => decide (v ∈ f.vertices)) f = true := by simpa using hvf
      refine (replace_filter_perm hP hf (hi.facesAt v hv) [f.setFinal]).trans ?_
      refine List.Perm.symm ((filter_replace_perm _ [f.setFinal] hf).trans ?_)
      simp [List.filter_cons, hvert, hvf]
    · have hP : (fun f : Face => decide (v ∈ f.vertices)) f = false := by simpa using hvf
      refine (replace_filter_perm_neg hP (hi.facesAt v hv) [f.setFinal]).trans ?_
      refine List.Perm.symm ((filter_replace_perm _ [f.setFinal] hf).trans ?_)
      simp [List.filter_cons, hvert, hvf]
  · intro f' h v hv
    rcases hmem f' h with rfl | e
    · exact hi.subset f hf v hv
    · exact hi.subset f' e v hv
  · have h1 : ∀ a b, (makeFaceFinal f g).Edge a b → g.Edge a b := by
      intro a b ⟨f', h, he⟩
      rcases hmem f' h with rfl | e
      · exact ⟨f, hf, (face_edge_congr hvert a b).1 he⟩
      · exact ⟨f', e, he⟩
    have h2 : ∀ a b, g.Edge a b → (makeFaceFinal f g).Edge a b := by
      intro a b ⟨f', h, he⟩
      by_cases e : f' = f
      · exact ⟨f.setFinal, hsf, (face_edge_congr hvert a b).2 (e ▸ he)⟩
      · exact ⟨f', by rw [hfaces]; exact mem_replace_of_ne h e, he⟩
    exact fun a b h => h2 _ _ (hi.sym _ _ (h1 _ _ h))
  · have hp : (makeFaceFinal f g).finals.Perm (f.setFinal :: g.finals) := by
      unfold Graph.finals
      rw [hfaces]
      refine (filter_replace_perm _ [f.setFinal] hf).trans ?_
      rw [filter_erase_of_neg (by simpa using hfin)]
      simp [Face.setFinal]
    rw [listSum_perm _ hp, listSum_cons]
    simp only [hvert]
    omega

/-! ### Splitting a face -/

/-- The face that is cut off. -/
def splitF1 (u w : Nat) (l ws : List Nat) : Face := ⟨ws.reverse ++ ([u] ++ l ++ [w]), false⟩

/-- The remaining face. -/
def splitF2 (u w : Nat) (m ws : List Nat) : Face := ⟨[w] ++ m ++ [u] ++ ws, false⟩

theorem splitFace_eq (g : Graph) (u w : Nat) (f : Face) (ws l m : List Nat)
    (hb1 : between f.vertices u w = l) (hb2 : between f.vertices w u = m) :
    splitFace g u w f ws = (splitF1 u w l ws, splitF2 u w m ws,
      ⟨replace f [splitF2 u w m ws] g.faces ++ [splitF1 u w l ws], g.countVertices + ws.length,
        replacefacesAt [w] f [splitF1 u w l ws, splitF2 u w m ws]
          (replacefacesAt [u] f [splitF2 u w m ws, splitF1 u w l ws]
            (replacefacesAt m f [splitF2 u w m ws]
              (replacefacesAt l f [splitF1 u w l ws] g.faceListAt))) ++
          List.replicate ws.length [splitF1 u w l ws, splitF2 u w m ws],
        g.heights ++ heightsNewVertices (g.heights.getD u 0) (g.heights.getD w 0) ws.length⟩) := by
  simp [splitFace, split_face, hb1, hb2, splitF1, splitF2]

theorem split_nodup1 {u w : Nat} {l m ws : List Nat} {n : Nat} (hK : (u :: l ++ w :: m).Nodup)
    (hwr : ws.reverse.Nodup) (hold : ∀ x ∈ u :: l ++ w :: m, x < n) (hnew : ∀ x ∈ ws, n ≤ x) :
    (ws.reverse ++ ([u] ++ l ++ [w])).Nodup := by
  list_tac

theorem split_nodup2 {u w : Nat} {l m ws : List Nat} {n : Nat} (hK : (u :: l ++ w :: m).Nodup)
    (hws : ws.Nodup) (hold : ∀ x ∈ u :: l ++ w :: m, x < n) (hnew : ∀ x ∈ ws, n ≤ x) :
    ([w] ++ m ++ [u] ++ ws).Nodup := by
  list_tac

theorem split_mem_cases {u w : Nat} {l m ws : List Nat} {n : Nat} (hK : (u :: l ++ w :: m).Nodup)
    (hold : ∀ x ∈ u :: l ++ w :: m, x < n) (hnew : ∀ x ∈ ws, n ≤ x) (v : Nat) :
    (v ∈ l → v ∉ m ∧ v ≠ u ∧ v ≠ w ∧ v ∉ ws) ∧ (v ∈ m → v ∉ l ∧ v ≠ u ∧ v ≠ w ∧ v ∉ ws) ∧
    (v = u → v ∉ l ∧ v ∉ m ∧ v ≠ w ∧ v ∉ ws) ∧ (v = w → v ∉ l ∧ v ∉ m ∧ v ≠ u ∧ v ∉ ws) ∧
    (v ∈ ws → v ∉ l ∧ v ∉ m ∧ v ≠ u ∧ v ≠ w) := by
  list_tac

theorem split_facesAt_perm {P : Face → Bool} {faces F : List Face} {f f₁ f₂ : Face}
    (hf : f ∈ faces) (hF : F.Perm (faces.filter P)) (hPf : P f = true) {ys : List Face}
    (hys : ys.Perm ([f₂].filter P ++ [f₁].filter P)) :
    (replace f ys F).Perm ((replace f [f₂] faces ++ [f₁]).filter P) := by
  refine (replace_filter_perm hPf hf hF ys).trans ?_
  rw [List.filter_append]
  refine List.Perm.symm (((filter_replace_perm P [f₂] hf).append_right _).trans ?_)
  refine List.Perm.symm ((hys.append_right _).trans ?_)
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem split_facesAt_perm_neg {P : Face → Bool} {faces F : List Face} {f f₁ f₂ : Face}
    (hf : f ∈ faces) (hF : F.Perm (faces.filter P)) (hPf : P f = false) (h1 : P f₁ = false)
    (h2 : P f₂ = false) : F.Perm ((replace f [f₂] faces ++ [f₁]).filter P) := by
  rw [List.filter_append]
  refine List.Perm.symm (((filter_replace_perm P [f₂] hf).append_right _).trans ?_)
  rw [filter_erase_of_neg hPf]
  simp only [List.filter_cons, h1, h2, List.filter_nil]
  simpa using hF.symm

theorem splitFace_spec {g : Graph} (hi : Inv g) {f : Face} (hf : f ∈ g.faces)
    (hfin : f.final = false) {u w : Nat} {l m : List Nat}
    (hr : Rot f.vertices (u :: l ++ w :: m)) (k : Nat) (h1 : l ≠ [] ∨ 0 < k)
    (h2 : m ≠ [] ∨ 0 < k) :
    ∃ f₁ f₂ g', splitFace g u w f (upt g.countVertices (g.countVertices + k)) = (f₁, f₂, g') ∧
      f₂.vertices = w :: m ++ u :: upt g.countVertices (g.countVertices + k) ∧
      f₂.final = false ∧ f₂ ∈ g'.faces ∧ Inv g' ∧ g'.finals = g.finals := by
  obtain ⟨_, hn⟩ := hi.faces_ok f hf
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
  have hfin1 : f₁.final = false := by rw [hf1]; rfl
  have hfin2 : f₂.final = false := by rw [hf2]; rfl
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
  refine ⟨f₁, f₂, g', key, ?_, hfin2, hm2, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hv2e]; simp
  · -- faces_ok
    intro f' h
    rcases hmem f' h with rfl | rfl | e
    · refine ⟨?_, hn1⟩
      rw [hv1e]
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil, hwsl]
      rcases h1 with h | h
      · have := List.length_pos_iff.2 h; omega
      · omega
    · refine ⟨?_, hn2⟩
      rw [hv2e]
      simp only [List.length_append, List.length_cons, List.length_nil, hwsl]
      rcases h2 with h | h
      · have := List.length_pos_iff.2 h; omega
      · omega
    · exact hi.faces_ok f' e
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
        rw [if_pos a1]
        refine split_facesAt_perm hf hF (by simp [hvf, a1]) ?_
        simp [List.filter_cons, hv1, hv2, a1, b2, b3, b4, hnws]
      · by_cases a2 : v ∈ m
        · obtain ⟨_, b3, b4, _⟩ := hc.2.1 a2
          rw [if_neg a1, if_pos a2]
          refine split_facesAt_perm hf hF (by simp [hvf, a2]) ?_
          simp [List.filter_cons, hv1, hv2, a1, a2, b3, b4, hnws]
        · by_cases a3 : v = u
          · rw [if_neg a1, if_neg a2, if_pos a3]
            refine split_facesAt_perm hf hF (by simp [hvf, a3]) ?_
            have e1 : decide (v ∈ f₁.vertices) = true := by simp [hv1, a3]
            have e2 : decide (v ∈ f₂.vertices) = true := by simp [hv2, a3]
            simp only [List.filter_cons, List.filter_nil, e1, e2, if_true]
            exact List.Perm.refl _
          · by_cases a4 : v = w
            · rw [if_neg a1, if_neg a2, if_neg a3, if_pos a4]
              refine split_facesAt_perm hf hF (by simp [hvf, a4]) ?_
              have e1 : decide (v ∈ f₁.vertices) = true := by simp [hv1, a4]
              have e2 : decide (v ∈ f₂.vertices) = true := by simp [hv2, a4]
              simp only [List.filter_cons, List.filter_nil, e1, e2, if_true]
              exact List.Perm.swap _ _ _
            · rw [if_neg a1, if_neg a2, if_neg a3, if_neg a4]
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
  · -- sym
    have Ef : ∀ a b, f.Edge a b ↔
        (PathEdge (u :: l ++ [w]) a b ∨ PathEdge (w :: m ++ [u]) a b) := by
      intro a b
      rw [face_edge_iff hn (K := l ++ w :: m) (by simp) hr]
      have e : u :: (l ++ w :: m) ++ [u] = (u :: l) ++ w :: (m ++ [u]) := by simp
      rw [e, pathEdge_append]
      simp
    have E1 : ∀ a b, f₁.Edge a b ↔
        (PathEdge (u :: l ++ [w]) a b ∨ PathEdge (w :: ws.reverse ++ [u]) a b) := by
      intro a b
      have hrot : Rot f₁.vertices (u :: (l ++ w :: ws.reverse)) := by
        rw [hv1e]
        simpa using rot_append ws.reverse ([u] ++ l ++ [w])
      rw [face_edge_iff hn1 (K := l ++ w :: ws.reverse) (by simp) hrot]
      have e : u :: (l ++ w :: ws.reverse) ++ [u] = (u :: l) ++ w :: (ws.reverse ++ [u]) := by simp
      rw [e, pathEdge_append]
      simp
    have E2 : ∀ a b, f₂.Edge a b ↔
        (PathEdge (w :: m ++ [u]) a b ∨ PathEdge (u :: ws ++ [w]) a b) := by
      intro a b
      have hrot : Rot f₂.vertices (w :: (m ++ u :: ws)) := by
        rw [hv2e]
        simpa using Rot.refl ([w] ++ m ++ [u] ++ ws)
      rw [face_edge_iff hn2 (K := m ++ u :: ws) (by simp) hrot]
      have e : w :: (m ++ u :: ws) ++ [w] = (w :: m) ++ u :: (ws ++ [w]) := by simp
      rw [e, pathEdge_append]
      simp
    have hrev : ∀ a b, PathEdge (w :: ws.reverse ++ [u]) a b ↔ PathEdge (u :: ws ++ [w]) b a := by
      intro a b
      have e : (u :: ws ++ [w]).reverse = w :: ws.reverse ++ [u] := by simp
      rw [← e]
      exact pathEdge_reverse
    have hold_new : ∀ a b, g.Edge a b → g'.Edge a b := by
      intro a b ⟨f', h, he⟩
      by_cases e : f' = f
      · rw [e] at he
        rcases (Ef a b).1 he with p | p
        · exact ⟨f₁, hm1, (E1 a b).2 (Or.inl p)⟩
        · exact ⟨f₂, hm2, (E2 a b).2 (Or.inl p)⟩
      · exact ⟨f', hmold f' h e, he⟩
    intro a b ⟨f', h, he⟩
    rcases hmem f' h with rfl | rfl | e
    · rcases (E1 a b).1 he with p | p
      · exact hold_new _ _ (hi.sym _ _ ⟨f, hf, (Ef a b).2 (Or.inl p)⟩)
      · exact ⟨f₂, hm2, (E2 b a).2 (Or.inr ((hrev a b).1 p))⟩
    · rcases (E2 a b).1 he with p | p
      · exact hold_new _ _ (hi.sym _ _ ⟨f, hf, (Ef a b).2 (Or.inr p)⟩)
      · exact ⟨f₁, hm1, (E1 b a).2 (Or.inr ((hrev b a).2 p))⟩
    · exact hold_new _ _ (hi.sym _ _ ⟨f', e, he⟩)
  · -- finals
    unfold Graph.finals
    rw [hfaces, List.filter_append, filter_final_replace hfin (by simp [hfin2])]
    simp [hfin1]

end Tame
