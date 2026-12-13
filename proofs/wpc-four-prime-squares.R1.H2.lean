import OMAReductions.R_wpc_four_prime_squares_R1

-- Step wpc-four-prime-squares.R1.H2: hypothesis H2 of reduction wpc-four-prime-squares.R1
-- Credit: @El-Mallakh
-- H2 := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 48 = 28 →     ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧       n = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

theorem OMA.solution : OMA.R_wpc_four_prime_squares_R1.H2 := by
  sorry

