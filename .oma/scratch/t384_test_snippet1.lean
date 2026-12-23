theorem test_prime_8846882400486017455380964652337821473 : Nat.Prime 8846882400486017455380964652337821473 := by
  refine prime_of_pocklington 8846882400486017455380964652337821473 5 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 8846882400486017455380964652337821473).mp (by rw [Nat.cast_pow, Nat.cast_one]; native_decide)
  · intro q hq hq'
    have hfac : q ∣ (((2 ^ 5 * 3) * 3226492703761) * 28561981528004408409187) := by
      have hN : (((2 ^ 5 * 3) * 3226492703761) * 28561981528004408409187) = 8846882400486017455380964652337821472 := by norm_num
      rw [hN]; exact hq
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
          exact coprime_of_zmod_val_ne_one 8846882400486017455380964652337821473 5 ((8846882400486017455380964652337821473 - 1) / 2) 8846882400486017455380964652337821472 (by omega) (by omega) (by native_decide) (by native_decide)
        ·
          have hqi : q ∣ 3 := hq'.dvd_of_dvd_pow h
          have hq1 : q = 3 := by
            have := (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 8846882400486017455380964652337821473 5 ((8846882400486017455380964652337821473 - 1) / 3) 6803182307327905068850368969968683371 (by omega) (by omega) (by native_decide) (by native_decide)
      ·
        have hqi : q ∣ 3226492703761 := hq'.dvd_of_dvd_pow h
        have hq1 : q = 3226492703761 := by
          have := (by norm_num : Nat.Prime 3226492703761).eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 8846882400486017455380964652337821473 5 ((8846882400486017455380964652337821473 - 1) / 3226492703761) 304638601038515974244635401100229720 (by omega) (by omega) (by native_decide) (by native_decide)
    ·
      have hqi : q ∣ 28561981528004408409187 := hq'.dvd_of_dvd_pow h
      have hq1 : q = 28561981528004408409187 := by
        have := (by norm_num : Nat.Prime 28561981528004408409187).eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 8846882400486017455380964652337821473 5 ((8846882400486017455380964652337821473 - 1) / 28561981528004408409187) 436307535934498279256298074181472385 (by omega) (by omega) (by native_decide) (by native_decide)