import OMAReductions.R_mo_301581_R1_H2_R1

-- Step mo-301581.R1.H2.R1.H2: hypothesis H2 of reduction mo-301581.R1.H2.R1
-- Credit: @El-Mallakh
-- H2 := ∀ n : ℕ, 10000 < n → 1 < n → ¬ (∃ s : ℕ, 2 ≤ s ∧ s ≤ 4 ∧ s ≤ n ∧ (∀ q ∈ (n - s).primeFactors, q % 4 = 3 → Even (padicValNat q (n - s)))) → ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + Nat.centralBinom c + Nat.centralBinom d

theorem OMA.solution : OMA.R_mo_301581_R1_H2_R1.H2 := by
  sorry

