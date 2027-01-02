import Mathlib

-- P1: full-power divisibility (root name, no side conditions)
example (x : ℕ) : 2 ^ padicValNat 2 x ∣ x := pow_padicValNat_dvd

-- P2: exactness (Fact instance needed)
example (x : ℕ) (hx : x ≠ 0) : ¬ 2 ^ (padicValNat 2 x + 1) ∣ x :=
  pow_succ_padicValNat_not_dvd (p := 2) hx

example (x n : ℕ) (hx : x ≠ 0) : 2 ^ n ∣ x ↔ n ≤ padicValNat 2 x :=
  padicValNat_dvd_iff_le (p := 2) hx

-- P3: Coprime 2 m for odd m
example (m : ℕ) (h : Odd m) : Nat.Coprime 2 m :=
  Nat.coprime_comm.mpr (Nat.coprime_two_right.mpr h)

-- P4: totient of prime power, symbolic
example (a : ℕ) (ha : 1 ≤ a) : Nat.totient (2 ^ a) = 2 ^ (a - 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (Nat.succ_pos b)]
  simp

-- P5: phi(2m) = phi(m) for odd m
example (m : ℕ) (h : Odd m) : Nat.totient (2 * m) = Nat.totient m := by
  rw [Nat.totient_mul (Nat.coprime_comm.mpr (Nat.coprime_two_right.mpr h)),
      Nat.totient_two, Nat.one_mul]

-- P6: 2||x gives odd half
example (x : ℕ) (h2 : 2 ∣ x) (h4 : ¬ 4 ∣ x) : Odd (x / 2) := by
  obtain ⟨w, hw⟩ := h2
  have hw2 : x = 2 * w := by omega
  have hodd : w % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
    · exfalso
      have : 4 ∣ x := ⟨w / 2, by omega⟩
      exact h4 this
    · exact h1
  have : Odd w := Nat.odd_iff.mpr hodd
  exact ⟨w / 2, by omega⟩

-- P7: swap 2^a <-> 3*2^(a-1), phi identity symbolic
example (a : ℕ) (ha : 2 ≤ a) :
    Nat.totient (3 * 2 ^ (a - 1)) = Nat.totient (2 ^ a) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have e0 : b + 2 - 1 = b + 1 := by omega
  rw [e0]
  have hcp : Nat.Coprime 3 (2 ^ (b + 1)) :=
    (by norm_num : Nat.Coprime 3 2) |>.pow_right (b + 1)
  rw [Nat.totient_mul hcp,
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
  have e1 : b + 1 - 1 = b := by omega
  have e2 : b + 2 - 1 = b + 1 := by omega
  rw [e1, e2, Nat.pow_succ]
  ring

-- P8: decide phi(21) = 12
example : Nat.totient 21 = 12 := by decide

-- P9: Coprime 2^a 2029^m building blocks for S8
example (m k : ℕ) : Nat.Coprime (2 ^ m * 2029 ^ k) (3 * 2 ^ (m - 1) * 2029 ^ k) → True := fun _ => trivial
example : Nat.Coprime (2 ^ 2) (2029 ^ 2) := by norm_num
