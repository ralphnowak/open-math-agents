import OMAStatements.S_mo_466940

open MeasureTheory OMA.S_mo_466940

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466940.main) := fun h => by
  have := h.1 PUnit inferInstance (.dirac ()) inferInstance ⊤ (fun _ _ => -1) 32 1 (1 / 2)
    (fun _ => measurable_const) one_pos (by norm_num) (by norm_num) (by simp)
  have l := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  rw [show firstEvent _ _ _ _ _ _ = ∅ from Set.eq_empty_of_forall_notMem fun ω hω => by
    simp [firstEvent, condExp_const (Filtration.le _ _)] at hω; norm_num at hω; linarith] at this
  norm_num at this
