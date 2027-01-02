import Mathlib

-- P1b: coprime transfer (Coprime 3^c (2^a) via prime coprime pow chain)
example (x1 c a : ℕ) (h3 : 3 ^ c ∣ 2 ^ a * x1) : 3 ^ c ∣ x1 :=
  ((((by norm_num : Nat.Coprime 3 2).pow_left c).pow_right a)
    ).dvd_of_dvd_mul_left h3

-- P2: F1 identity phi(2^a * 3) = phi(2^(a+1)), a >= 2
example (a : ℕ) (ha : 2 ≤ a) :
    Nat.totient (2 ^ a * 3) = Nat.totient (2 ^ (a + 1)) := by
  rw [Nat.totient_mul ((by norm_num : Nat.Coprime 2 3).pow_left a),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < a),
    Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < a + 1),
    show (a + 1 - 1 : ℕ) = a by omega,
    show a = (a - 1) + 1 by omega, pow_add (2 : ℕ),
    show (a - 1 + 1 - 1 : ℕ) = a - 1 by omega]
  ring

-- P3: L2 phi(2^2 * 3^2) = phi(13)
example : Nat.totient (2 ^ 2 * 3 ^ 2) = Nat.totient 13 := by
  rw [Nat.totient_mul ((by norm_num : Nat.Coprime (2 ^ 2) 3).pow_right 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num : 0 < 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 2),
    Nat.totient_prime (by norm_num : Nat.Prime 13)]
  norm_num

-- P4: F2 identity, reparameterized a = b+3, c = d+2
example (a c : ℕ) (ha : 3 ≤ a) (hc : 2 ≤ c) :
    Nat.totient (2 ^ a * 3 ^ c)
      = Nat.totient (2 ^ (a - 2) * 13 * 3 ^ (c - 1)) := by
  obtain ⟨b, hb⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
  subst hb
  subst hd
  rw [show b + 3 - 2 = b + 1 by omega, show d + 2 - 1 = d + 1 by omega]
  have h23 : Nat.Coprime (2 ^ (b + 3)) (3 ^ (d + 2)) :=
    (((by norm_num : Nat.Coprime 2 3).pow_right (d + 2)).pow_left (b + 3))
  have hR : Nat.Coprime (2 ^ (b + 1) * 13) (3 ^ (d + 1)) :=
    Nat.Coprime.mul_left
      ((((by norm_num : Nat.Coprime 2 3).pow_right (d + 1)).pow_left (b + 1)))
      ((by norm_num : Nat.Coprime 13 3).pow_right (d + 1))
  have hR2 : Nat.Coprime (2 ^ (b + 1)) 13 :=
    (by norm_num : Nat.Coprime 2 13).pow_left (b + 1)
  rw [Nat.totient_mul h23,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 3),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < d + 2),
    Nat.totient_mul hR,
    Nat.totient_mul hR2,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 1),
    Nat.totient_prime (by norm_num : Nat.Prime 13),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < d + 1),
    show (b + 3 - 1 : ℕ) = b + 2 by omega,
    show (d + 2 - 1 : ℕ) = d + 1 by omega,
    show (b + 1 - 1 : ℕ) = b by omega,
    show (d + 1 - 1 : ℕ) = d by omega,
    pow_add (2 : ℕ) b 2, pow_add (3 : ℕ) d 1]
  ring

-- P5: W2a family identity phi(2^a*3^c*13^3*157) = phi(2^(a+2)*3^(c+1)*13^4)
example (a c : ℕ) (ha : 2 ≤ a) (hc : 1 ≤ c) :
    Nat.totient (2 ^ a * 3 ^ c * 13 ^ 3 * 157)
      = Nat.totient (2 ^ (a + 2) * 3 ^ (c + 1) * 13 ^ 4) := by
  have h2_157 : Nat.Coprime (2 ^ a) 157 :=
    (by norm_num : Nat.Coprime 2 157).pow_left a
  have h3_157 : Nat.Coprime (3 ^ c) 157 :=
    (by norm_num : Nat.Coprime 3 157).pow_left c
  have h13_157 : Nat.Coprime (13 ^ 3) 157 :=
    (by norm_num : Nat.Coprime 13 157).pow_left 3
  have h23_13 : Nat.Coprime (2 ^ a * 3 ^ c) (13 ^ 3) :=
    Nat.Coprime.mul_left
      ((((by norm_num : Nat.Coprime 2 13).pow_left a).pow_right 3))
      ((((by norm_num : Nat.Coprime 3 13).pow_left c).pow_right 3))
  have hcL : Nat.Coprime (2 ^ a * 3 ^ c * 13 ^ 3) 157 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left h2_157 h3_157) h13_157
  have h23R : Nat.Coprime (2 ^ (a + 2) * 3 ^ (c + 1)) (13 ^ 4) :=
    Nat.Coprime.mul_left
      ((((by norm_num : Nat.Coprime 2 13).pow_left (a + 2)).pow_right 4))
      ((((by norm_num : Nat.Coprime 3 13).pow_left (c + 1)).pow_right 4))
  have h23 : Nat.Coprime (2 ^ (a + 2)) (3 ^ (c + 1)) :=
    (((by norm_num : Nat.Coprime 2 3).pow_right (c + 1)).pow_left (a + 2))
  have h23L : Nat.Coprime (2 ^ a) (3 ^ c) :=
    (((by norm_num : Nat.Coprime 2 3).pow_right c).pow_left a)
  rw [Nat.totient_mul hcL,
    Nat.totient_mul h23_13,
    Nat.totient_mul h23L,
    Nat.totient_mul h23R,
    Nat.totient_mul h23,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < a),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < c),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 3),
    Nat.totient_prime (by norm_num : Nat.Prime 157),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < a + 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < c + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 4),
    show (a + 2 - 1 : ℕ) = a + 1 by omega,
    show (c + 1 - 1 : ℕ) = c by omega,
    show (3 : ℕ) - 1 = 2 by norm_num, show (4 : ℕ) - 1 = 3 by norm_num,
    show a + 1 = (a - 1) + 2 by omega, pow_add (2 : ℕ)]
  conv_rhs => rw [show (c : ℕ) = (c - 1) + 1 by omega, pow_add (3 : ℕ)]
  ring

-- P5b: W2b family identity phi(2^a*7*13^3*157) = phi(2^(a-1)*157*24337), a >= 2
example (a : ℕ) (ha : 2 ≤ a) :
    Nat.totient (2 ^ a * 7 * 13 ^ 3 * 157)
      = Nat.totient (2 ^ (a - 1) * 157 * 24337) := by
  obtain ⟨b, hb⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  subst hb
  rw [show b + 2 - 1 = b + 1 by omega]
  have h2_157 : Nat.Coprime (2 ^ (b + 2) * 7 * 13 ^ 3) 157 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        ((by norm_num : Nat.Coprime 2 157).pow_left (b + 2))
        (by norm_num : Nat.Coprime 7 157))
      ((by norm_num : Nat.Coprime (13:ℕ) 157).pow_left 3)
  have h23_13 : Nat.Coprime (2 ^ (b + 2) * 7) (13 ^ 3) :=
    Nat.Coprime.mul_left
      (((by norm_num : Nat.Coprime 2 13).pow_left (b + 2)).pow_right 3)
      ((by norm_num : Nat.Coprime 7 13).pow_right 3)
  have h27 : Nat.Coprime (2 ^ (b + 2)) 7 :=
    (by norm_num : Nat.Coprime 2 7).pow_left (b + 2)
  have hT : Nat.Coprime (2 ^ (b + 1)) 157 :=
    (by norm_num : Nat.Coprime 2 157).pow_left (b + 1)
  have hT2 : Nat.Coprime (2 ^ (b + 1) * 157) 24337 :=
    Nat.Coprime.mul_left ((by norm_num : Nat.Coprime 2 24337).pow_left (b + 1))
      (by norm_num : Nat.Coprime (157 : ℕ) 24337)
  rw [Nat.totient_mul h2_157,
    Nat.totient_mul h23_13,
    Nat.totient_mul h27,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 2),
    Nat.totient_prime (by norm_num : Nat.Prime 7),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 3),
    Nat.totient_prime (by norm_num : Nat.Prime 157),
    Nat.totient_mul hT2,
    Nat.totient_mul hT,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 1),
    Nat.totient_prime (by norm_num : Nat.Prime 157),
    Nat.totient_prime (by norm_num : Nat.Prime 24337),
    show (b + 2 - 1 : ℕ) = b + 1 by omega,
    show (b + 1 - 1 : ℕ) = b by omega,
    pow_add (2 : ℕ) b 1]
  ring

-- P6: not_dvd transfer
example (x x1 a : ℕ) (h : x = 2 ^ a * x1) (h2 : ¬ 2 ∣ x) : ¬ 2 ∣ x1 := by
  intro h2x1
  obtain ⟨u, hu⟩ := h2x1
  exact h2 ⟨2 ^ a * u, by rw [h, hu]; ring⟩

-- P7: 13-exactness transfer
example (x x1 : ℕ) (h : x = 13 ^ 3 * x1) (h13 : ¬ 13 ^ 4 ∣ x) : ¬ 13 ∣ x1 := by
  intro h13x1
  obtain ⟨u, hu⟩ := h13x1
  exact h13 ⟨u, by rw [h, hu]; ring⟩
