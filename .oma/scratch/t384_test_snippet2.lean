theorem test_prime_2197840784473 : Nat.Prime 2197840784473 := by
  refine prime_of_pocklington 2197840784473 7 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 2197840784473).mp (by rw [Nat.cast_pow, Nat.cast_one]; native_decide)
  · intro q hq hq'
    have hfac : q ∣ ((((2 ^ 3 * 3 ^ 3) * 41 ^ 2) * 677) * 8941) := by
      have hN : ((((2 ^ 3 * 3 ^ 3) * 41 ^ 2) * 677) * 8941) = 2197840784472 := by norm_num
      rw [hN]; exact hq
    rcases hq'.dvd_mul.mp h with h | h
    ·
      rcases hq'.dvd_mul.mp h with h | h
      ·
        rcases hq'.dvd_mul.mp h with h | h
        ·
          rcases hq'.dvd_mul.mp h with h | h
          ·
            have hqi : q ∣ 2 := hq'.dvd_of_dvd_pow h
            have hq1 : q = 2 := by
              have := (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hqi
              rcases this with h' | h' <;> omega
            subst hq1
            exact coprime_of_zmod_val_ne_one 2197840784473 7 ((2197840784473 - 1) / 2) 2197840784472 (by omega) (by omega) (by native_decide) (by native_decide)
          ·
            have hqi : q ∣ 3 := hq'.dvd_of_dvd_pow h
            have hq1 : q = 3 := by
              have := (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hqi
              rcases this with h' | h' <;> omega
            subst hq1
            exact coprime_of_zmod_val_ne_one 2197840784473 7 ((2197840784473 - 1) / 3) 2102694496142 (by omega) (by omega) (by native_decide) (by native_decide)
        ·
          have hqi : q ∣ 41 := hq'.dvd_of_dvd_pow h
          have hq1 : q = 41 := by
            have := (by norm_num : Nat.Prime 41).eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 2197840784473 7 ((2197840784473 - 1) / 41) 1277549812914 (by omega) (by omega) (by native_decide) (by native_decide)
      ·
        have hqi : q ∣ 677 := hq'.dvd_of_dvd_pow h
        have hq1 : q = 677 := by
          have := (by norm_num : Nat.Prime 677).eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 2197840784473 7 ((2197840784473 - 1) / 677) 2175214931985 (by omega) (by omega) (by native_decide) (by native_decide)
    ·
      have hqi : q ∣ 8941 := hq'.dvd_of_dvd_pow h
      have hq1 : q = 8941 := by
        have := (by norm_num : Nat.Prime 8941).eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 2197840784473 7 ((2197840784473 - 1) / 8941) 2192544302261 (by omega) (by omega) (by native_decide) (by native_decide)