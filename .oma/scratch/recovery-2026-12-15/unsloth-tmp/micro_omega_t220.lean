example (r j : ℕ) (hr : r < 2^98) (hj : 5 * r + 1 = 2^98 * j) : j = 4 := by
  have hpow : (2 : ℕ) ^ 98 = 316912650057057350374175801344 := by rfl
  rw [hpow] at hr hj
  have hj4 : j ≤ 4 := by
    by_contra hc
    omega
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> omega
