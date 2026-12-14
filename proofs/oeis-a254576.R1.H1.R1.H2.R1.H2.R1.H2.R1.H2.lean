import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @El-Mallakh
-- H2 := ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →   5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → ¬ 5 ∣ p - 2 →   98 ≤ (p - 2).primeFactors.card → p - 1 ≠ Nat.totient (p - 2) * 3

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  sorry

