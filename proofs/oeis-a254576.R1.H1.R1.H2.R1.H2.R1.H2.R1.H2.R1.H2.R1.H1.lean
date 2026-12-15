import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @El-Mallakh
-- H1 := ∀ n : ℕ, n ≠ 0 → Squarefree n → n%96=95 → ¬3 ∣ n → ¬5 ∣ n →     98 ≤ n.primeFactors.card → 13 ∈ n.primeFactors →     244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card →     (∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q%r ≠ 1) →     (∀ q ∈ n.primeFactors, q ∣ 3*(∏ r ∈ n.primeFactors.erase q, (r-1))+1) →     3*2^n.primeFactors.card ∣ n+1 →     n+1 ≠ 3*n.totient

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  sorry
