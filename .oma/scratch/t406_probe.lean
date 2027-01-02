import Mathlib

/-!
 t406 PROBE: the new totient cores discovered by the exhaustive
 inverse-totient + twin scan (t406_families.py, 0 failures).
 Every identity here is kernel-verified BEFORE the R14 main file,
 per the standing lesson.
-/

open Nat

-- small concrete totients (decide-first ordering)
lemma phi3 : Nat.totient 3 = 2 := by decide
lemma phi4 : Nat.totient 4 = 2 := by decide
lemma phi7 : Nat.totient 7 = 6 := by decide
lemma phi9 : Nat.totient 9 = 6 := by decide
lemma phi19 : Nat.totient 19 = 18 := by decide
lemma phi27 : Nat.totient 27 = 18 := by decide
lemma phi37 : Nat.totient 37 = 36 := by decide
lemma phi79 : Nat.totient 79 = 78 := by decide

-- primality of the two new star primes
lemma prime13183 : Nat.Prime 13183 := by norm_num
lemma prime342733 : Nat.Prime 342733 := by norm_num

-- the two new totients
lemma phi13183 : Nat.totient 13183 = 13182 := by
  rw [Nat.totient_prime prime13183]

lemma phi342733 : Nat.totient 342733 = 342732 := by
  rw [Nat.totient_prime prime342733]

-- CORE 1 (e=4, c=0): phi(13^4) = phi(3 * 13183) = 26364
lemma phi134 : Nat.totient (13 ^ 4) = 26364 := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num)]
  norm_num

lemma phi3times13183 : Nat.totient (3 * 13183) = 26364 := by
  have h : Nat.Coprime 3 13183 :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (3 : ℕ) ∣ 13183)
  rw [Nat.totient_mul h, phi13183, phi3]

lemma core1 : Nat.totient (13 ^ 4) = Nat.totient (3 * 13183) := by
  rw [phi134, phi3times13183]

-- CORE 2 (e=5): phi(13^5) = phi(342733) = 342732
lemma phi135 : Nat.totient (13 ^ 5) = 342732 := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num)]
  norm_num

lemma core2 : Nat.totient (13 ^ 5) = Nat.totient 342733 := by
  rw [phi135, phi342733]

-- the k=1 twin arithmetic identities
lemma id6x133 : 6 * 13 ^ 3 = 13182 := by norm_num
lemma id78x132 : 78 * 13 ^ 2 = 13182 := by norm_num

-- generic 13-power totient, symbolic exponent
lemma h13p (n : ℕ) (hn : 1 ≤ n) :
    Nat.totient (13 ^ n) = 12 * 13 ^ (n - 1) := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by omega)]
  have h : (13 : ℕ) - 1 = 12 := by norm_num
  rw [h, Nat.mul_comm]

-- K1 7-twin core: phi(7) * phi(13^(e+3)) = phi(13^e) * phi(13183)
lemma K1core (e : ℕ) (he : 1 ≤ e) :
    Nat.totient 7 * Nat.totient (13 ^ (e + 3))
      = Nat.totient (13 ^ e) * Nat.totient 13183 := by
  rw [phi7, h13p (e + 3) (by omega), h13p e he, phi13183]
  have h1 : e + 3 - 1 = e + 2 := by omega
  rw [h1]
  have h3 : (13 : ℕ) ^ (e + 2) = 13 ^ (e - 1) * 13 ^ 3 := by
    rw [show (e + 2 : ℕ) = (e - 1) + 3 by omega]
    exact pow_add 13 (e - 1) 3
  rw [h3, ← id6x133]
  ring

-- K1 79-twin core: phi(79) * phi(13^(e+2)) = phi(13^e) * phi(13183)
lemma K1core79 (e : ℕ) (he : 1 ≤ e) :
    Nat.totient 79 * Nat.totient (13 ^ (e + 2))
      = Nat.totient (13 ^ e) * Nat.totient 13183 := by
  rw [phi79, h13p (e + 2) (by omega), h13p e he, phi13183]
  have h1 : e + 2 - 1 = e + 1 := by omega
  rw [h1]
  have h3 : (13 : ℕ) ^ (e + 1) = 13 ^ (e - 1) * 13 ^ 2 := by
    rw [show (e + 1 : ℕ) = (e - 1) + 2 by omega]
    exact pow_add 13 (e - 1) 2
  rw [h3, ← id78x132]
  ring

-- 63 <-> 37 corner: phi(9 * 7) = phi(37) = 36
lemma phi63 : Nat.totient (9 * 7) = 36 := by
  have h : Nat.Coprime 9 7 := by
    rw [show (9 : ℕ) = 3 ^ 2 from by norm_num]
    exact ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (3 : ℕ) ∣ 7)).pow_left 2
  rw [Nat.totient_mul h, phi9, phi7]

lemma core6337 : Nat.totient (9 * 7) = Nat.totient 37 := by
  rw [phi63, phi37]

-- 7 <-> 9 swap (c=2 family)
lemma core79swap : Nat.totient 7 = Nat.totient 9 := by
  rw [phi7, phi9]

-- 19 <-> 27 swap (c=3 family)
lemma core1927 : Nat.totient 19 = Nat.totient 27 := by
  rw [phi19, phi27]

-- 4 * 13183 core (c>=4, e=4): phi(4 * 13183) = phi(13^4)
lemma core4x13183 : Nat.totient (4 * 13183) = Nat.totient (13 ^ 4) := by
  have h : Nat.Coprime 4 13183 :=
    ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2 : ℕ) ∣ 13183)).pow_left 2
  rw [Nat.totient_mul h, phi4, phi13183, phi134]

-- 3-freeze (c=1): phi(2^(a+1) * 13^e) = phi(2^a * 3 * 13^e) for a >= 1
lemma C1core (a e : ℕ) (ha : 1 ≤ a) (he : 1 ≤ e) :
    Nat.totient (2 ^ (a + 1) * 13 ^ e)
      = Nat.totient (2 ^ a * 3 * 13 ^ e) := by
  have hc213 : Nat.Coprime 2 13 := by norm_num
  have h21 : Nat.Coprime (2 ^ (a + 1)) (13 ^ e) :=
    (hc213.pow_left (a + 1)).pow_right e
  have h22 : Nat.Coprime (2 ^ a * 3) (13 ^ e) :=
    Nat.Coprime.mul_left
      ((hc213.pow_left a).pow_right e)
      ((by norm_num : Nat.Coprime 3 13).pow_right e)
  rw [Nat.totient_mul h21, Nat.totient_mul h22]
  have h23 : Nat.Coprime (2 ^ a) 3 :=
    (by norm_num : Nat.Coprime 2 3).pow_left a
  rw [Nat.totient_mul h23]
  have hp2a1 : Nat.totient (2 ^ (a + 1)) = 2 ^ a := by
    rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
    rw [show (a + 1 - 1 : ℕ) = a by omega]
    rw [show (2 : ℕ) - 1 = 1 by norm_num, Nat.mul_one]
  have hp2a : Nat.totient (2 ^ a) = 2 ^ (a - 1) := by
    rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
    rw [show (2 : ℕ) - 1 = 1 by norm_num, Nat.mul_one]
  rw [hp2a1, hp2a, h13p e he, phi3]
  have h2a : (2 : ℕ) ^ a = 2 * 2 ^ (a - 1) := by
    have h1 : a - 1 + 1 = a := by omega
    have h2 : (2 : ℕ) ^ (a - 1 + 1) = 2 * 2 ^ (a - 1) := pow_succ' 2 (a - 1)
    rw [h1] at h2
    exact h2
  rw [h2a]
  ring
