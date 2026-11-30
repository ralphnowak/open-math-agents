import OMAStatements.S_oeis_a009191

theorem OMA.solution : type_of% @OMA.S_oeis_a009191.main := fun k hk => by
  obtain ⟨p, hk', hp⟩ := Nat.exists_infinite_primes (k + 1)
  have h {m} (h0 : 0 < m) (hm : m ≤ k) : p.Coprime m :=
    hp.coprime_iff_not_dvd.2 fun h => by have := Nat.le_of_dvd h0 h; omega
  refine ⟨k * p ^ (k - 1), ?_⟩
  rw [OMA.S_oeis_a009191.a, ((h hk le_rfl).symm.pow_right _).card_divisors_mul,
    Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.sub_add_cancel hk,
    mul_comm _ k, Nat.gcd_mul_left, ((h (Finset.card_pos.2 (Nat.nonempty_divisors.2 hk.ne'))
      (Nat.card_divisors_le_self k)).pow_left _).gcd_eq_one, mul_one]
