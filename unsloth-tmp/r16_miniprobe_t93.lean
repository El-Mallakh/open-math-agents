import Mathlib
lemma factor_ne_three_probe (m : ℕ) (h3m : ¬ 3 ∣ m) (q : ℕ)
    (hq : q ∈ m.primeFactors) : q ≠ 3 := by
  intro hz
  have hd : 3 ∣ m := by
    rw [← hz]
    exact Nat.dvd_of_mem_primeFactors hq
  exact h3m hd
