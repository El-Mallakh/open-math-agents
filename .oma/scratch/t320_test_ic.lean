import Mathlib

-- t320 test: interval_cases scale check (691 cases + 691 omega goals).
example (i : ℕ) (hi : i < 691) : i ≤ 690 := by
  interval_cases i <;> omega
