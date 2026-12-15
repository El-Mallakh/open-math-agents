import Mathlib

namespace ProbeQ

lemma q4 (r : ℕ) : (5 * r + 1) % 5 = 1 := by
  rw [Nat.add_mod, Nat.mul_mod]
  simp
end ProbeQ
