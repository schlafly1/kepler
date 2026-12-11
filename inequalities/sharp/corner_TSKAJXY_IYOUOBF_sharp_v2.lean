  have hd : delta_x 8 4 4 4 4 4 = 128 := by unfold delta_x; norm_num
  have hT := sh_T_pos
  simp only [vol_x, gchi2_x, gchi3_x, gchi4_x, gchi5_x, gchi6_x, dih2_x, dih3_x, dih4_x, dih5_x, dih6_x,
    unit6, sh_dih_844444, sh_dih_484444, sh_dih_444844, hd, sh_sqrt4, sh_sqrt128, sh_sqrt8, gchi, mm1, mm2, tau0, const1, sol0]
  generalize Real.arccos (1/3) = a at hT ⊢
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have e1 : 4 * π - 20 * (3 * a - π) = 24 * π - 60 * a := by ring
  have e2 : 4 * π + 20 * π * -((3 * a - π) / π) = 24 * π - 60 * a := by field_simp; ring
  have h3 : 24 * π - 60 * a ≠ 0 := hT.ne'
  rw [e1, e2]
  have ha : a = (24 * π - (24 * π - 60 * a)) / 60 := by ring
  generalize 24 * π - 60 * a = T at h3 ha ⊢
  subst ha
  apply le_of_eq
  field_simp
  ring
