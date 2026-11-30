import OMAStatements.S_oeis_a057673

open OMA.S_oeis_a057673

theorem OMA.solution : type_of% @OMA.S_oeis_a057673.main := by
  classical
  have H {n p} (hp : Qualifies n p) (h : ∀ q < p, ¬ Qualifies n q) : a n = some p := by
    rw [a, dif_pos ⟨p, hp⟩, (Nat.find_eq_iff _).2 ⟨hp, h⟩]
  refine ⟨H (by unfold Qualifies; decide) (by unfold Qualifies; decide),
    H (by unfold Qualifies; decide) (by unfold Qualifies; decide), fun gb n hn => ?_⟩
  obtain ⟨p, q, hp, hq, h⟩ := gb (2 ^ n) (Nat.even_pow.2 ⟨even_two, by omega⟩)
    ((Nat.pow_le_pow_right two_pos hn).trans_lt' (by norm_num))
  have hQ : Qualifies n p := ⟨hp, by rw [h]; simpa [Nat.dist] using hq⟩
  have := hq.pos
  exact ⟨_, by rw [a, dif_pos ⟨p, hQ⟩], (Nat.find_min' _ hQ).trans_lt (by omega)⟩
