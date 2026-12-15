import Mathlib
#check @Nat.even_iff
#check @Nat.even_iff_two_dvd
example (m : ℕ) : 2 ∣ m := by
  rw [← Nat.even_iff]
  trivial
