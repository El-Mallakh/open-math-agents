import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3
-- Credit: @El-Mallakh
-- H2 := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →     ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,       let b := 2^a*c       let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)       5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →       (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →       u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →       (S.filter (fun q => ordCompl[2] (1+q)∈S ∧ 32∣1+q)).card ≤ K

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H2 := by
  sorry

