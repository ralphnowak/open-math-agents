import OMAStatements.S_oeis_a191626

theorem OMA.solution : type_of% @OMA.S_oeis_a191626.main := fun d =>
  Set.infinite_of_injOn_mapsTo (f := Nat.cast) Int.ofNat_injective.injOn
    (fun n hn => ⟨by simpa [sub_eq_add_neg] using hn 0, by simpa using hn 1,
      by simpa [sub_eq_add_neg] using hn 2, by simpa using hn 3⟩)
    (d 4 ![6, 6, 36, 36] ![-1, 1, -1, 1] (by decide) (by decide)
      fun p hp => ⟨0, fun i => by fin_cases i <;> simp [show ¬ (p : ℤ) ∣ 1 by exact_mod_cast hp.not_dvd_one]⟩)
