  have hT := sh_T_pos
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  simp only [gamma3f_x_div_sqrtdelta, sh_se, sh_dd, sh_sqrt4, sh_sqrt8, lfun, mm1, mm2, tau0, sol0]
  generalize Real.arccos (1/3) = a at hT ⊢
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have e1 : 4 * π - 20 * (3 * a - π) = 24 * π - 60 * a := by ring
  have h3 : 24 * π - 60 * a ≠ 0 := hT.ne'
  rw [e1]
  have ha : a = (24 * π - (24 * π - 60 * a)) / 60 := by ring
  generalize 24 * π - 60 * a = T at h3 ha ⊢
  subst ha
  apply le_of_eq
  field_simp
  ring
