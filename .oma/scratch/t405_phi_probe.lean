import Mathlib

/-!
# t405 phi-family probe for the R13 kernelization (oeis-a014197.R1.H2.R1.H2)

Six NEW totient-twin families, all verified as exact integers over grids
BEFORE kernelization (.oma/scratch/t405_families_final.py, ZERO failures):

 G1  (R2corner): phi(2^a * 7^k * 13^3 * 157) = phi(2^(a-1) * 3 * 7^k * 13^3 * 157)
     (a >= 2, k >= 2) - the 3 is the world-never-prime (not-3|x).
 F3  (R4', c=1): phi(2^a * 3 * 13^e) = phi(2^(a+1) * 13^e) (a >= 2, e >= 1).
 F11 (R4', c>=2, UNIFIED a>=2): phi(2^a * 3^c * 13^e) =
     phi(2^(a-1) * 3^(c-1) * 7 * 13^e) (a >= 2, c >= 2, e >= 1).
     Absorbs G6 (a=2,e=1), F10a (a=2,e=2), F10b (a=2,e=3).
     SAFE only when 7 does not divide x (the 7 in T must not divide C).
 G8  (R4', 7|x, e=1): phi(2^a * 3^c * 7^g * 13) = phi(2^(a+2) * 3^(c+1) * 7^g)
     (a >= 2, c >= 1, g >= 1).
 G9  (R4', 7|x, e=2, S1-core lift): phi(2^a * 3^c * 7^g * 13^2) =
     phi(2^a * 3^c * 7^g * 157) (a >= 1, c >= 1, g >= 1).
     Absorbs the old G14 cell (e=2, c=1) - phi(13^2) = phi(157) = 156.
 G7  (R4', 7|x, e=3): phi(2^a * 3^c * 7^g * 13^3) =
     phi(2^(a-2) * 3^(c-1) * 7^g * 13^2 * 157) (a >= 3, c >= 2, g >= 1).
-/

namespace OMA.T405PhiProbe

/-- G1 (R2corner): phi(2^a*7^k*13^3*157) = phi(2^(a-1)*3*7^k*13^3*157),
a >= 2, k >= 2. -/
lemma phi_g1 (a k : ℕ) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    Nat.totient (2 ^ a * 7 ^ k * 13 ^ 3 * 157)
      = Nat.totient (2 ^ (a - 1) * 3 * 7 ^ k * 13 ^ 3 * 157) := by
  obtain ⟨b, hb⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  subst hb
  rw [show (b + 2 - 1 : ℕ) = b + 1 by omega]
  have hc1 : Nat.Coprime (2 ^ (b + 2) * 7 ^ k * 13 ^ 3) 157 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        ((by norm_num : Nat.Coprime 2 157).pow_left (b + 2))
        ((by norm_num : Nat.Coprime 7 157).pow_left k))
      ((by norm_num : Nat.Coprime 13 157).pow_left 3)
  have hc2 : Nat.Coprime (2 ^ (b + 2) * 7 ^ k) (13 ^ 3) :=
    Nat.Coprime.mul_left
      (((by norm_num : Nat.Coprime 2 13).pow_right 3).pow_left (b + 2))
      (((by norm_num : Nat.Coprime 7 13).pow_right 3).pow_left k)
  have hc3 : Nat.Coprime (2 ^ (b + 2)) (7 ^ k) :=
    ((by norm_num : Nat.Coprime 2 7).pow_right k).pow_left (b + 2)
  have hc1' : Nat.Coprime (2 ^ (b + 1) * 3 * 7 ^ k * 13 ^ 3) 157 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          ((by norm_num : Nat.Coprime 2 157).pow_left (b + 1))
          (by norm_num : Nat.Coprime 3 157))
        ((by norm_num : Nat.Coprime 7 157).pow_left k))
      ((by norm_num : Nat.Coprime 13 157).pow_left 3)
  have hc2' : Nat.Coprime (2 ^ (b + 1) * 3 * 7 ^ k) (13 ^ 3) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        ((by norm_num : Nat.Coprime 2 (13 ^ 3)).pow_left (b + 1))
        (by norm_num : Nat.Coprime 3 (13 ^ 3)))
      ((by norm_num : Nat.Coprime 7 (13 ^ 3)).pow_left k)
  have hc3' : Nat.Coprime (2 ^ (b + 1) * 3) (7 ^ k) :=
    Nat.Coprime.mul_left
      (((by norm_num : Nat.Coprime 2 7).pow_right k).pow_left (b + 1))
      ((by norm_num : Nat.Coprime 3 7).pow_right k)
  have hc4' : Nat.Coprime (2 ^ (b + 1)) 3 :=
    (by norm_num : Nat.Coprime 2 3).pow_left (b + 1)
  rw [Nat.totient_mul hc1, Nat.totient_mul hc2, Nat.totient_mul hc3,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by omega : 0 < k),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 3),
    Nat.totient_prime (by norm_num : Nat.Prime 157),
    Nat.totient_mul hc1', Nat.totient_mul hc2', Nat.totient_mul hc3',
    Nat.totient_mul hc4',
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 1),
    Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by omega : 0 < k),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 3),
    Nat.totient_prime (by norm_num : Nat.Prime 157),
    show (b + 2 - 1 : ℕ) = b + 1 by omega,
    show (b + 1 - 1 : ℕ) = b by omega,
    pow_succ (2 : ℕ) b]
  ring

/-- F3 (R4', c=1): phi(2^a*3*13^e) = phi(2^(a+1)*13^e), a >= 2, e >= 1. -/
lemma phi_f3 (a e : ℕ) (ha : 2 ≤ a) (he : 1 ≤ e) :
    Nat.totient (2 ^ a * 3 * 13 ^ e) = Nat.totient (2 ^ (a + 1) * 13 ^ e) := by
  obtain ⟨b, hb⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  subst hb
  subst hf
  rw [show (b + 2 + 1 : ℕ) = b + 3 by omega]
  have hL1 : Nat.Coprime (2 ^ (b + 2) * 3) (13 ^ (f + 1)) :=
    Nat.Coprime.mul_left
      (((by norm_num : Nat.Coprime 2 13).pow_right (f + 1)).pow_left (b + 2))
      ((by norm_num : Nat.Coprime 3 13).pow_right (f + 1))
  have hL2 : Nat.Coprime (2 ^ (b + 2)) 3 :=
    (by norm_num : Nat.Coprime 2 3).pow_left (b + 2)
  have hR1 : Nat.Coprime (2 ^ (b + 3)) (13 ^ (f + 1)) :=
    ((by norm_num : Nat.Coprime 2 13).pow_right (f + 1)).pow_left (b + 3)
  rw [Nat.totient_mul hL1, Nat.totient_mul hL2,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 2),
    Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by omega : 0 < f + 1),
    Nat.totient_mul hR1,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 3),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by omega : 0 < f + 1),
    show (b + 2 - 1 : ℕ) = b + 1 by omega,
    show (b + 3 - 1 : ℕ) = b + 2 by omega,
    show (f + 1 - 1 : ℕ) = f by omega,
    show (b + 2 : ℕ) = b + 1 + 1 by omega,
    pow_add (2 : ℕ) (b + 1) 1,
    show (2 : ℕ) ^ 1 = 2 by norm_num]
  ring

/-- F11 (R4', c>=2, UNIFIED a>=2): phi(2^a*3^c*13^e) =
phi(2^(a-1)*3^(c-1)*7*13^e), a >= 2, c >= 2, e >= 1. The 7 in T is safe
exactly when 7 does not divide x. -/
lemma phi_f11 (a c e : ℕ) (ha : 2 ≤ a) (hc : 2 ≤ c) (he : 1 ≤ e) :
    Nat.totient (2 ^ a * 3 ^ c * 13 ^ e)
      = Nat.totient (2 ^ (a - 1) * 3 ^ (c - 1) * 7 * 13 ^ e) := by
  obtain ⟨b, hb⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  subst hb
  subst hd
  subst hf
  rw [show (b + 2 - 1 : ℕ) = b + 1 by omega,
    show (d + 2 - 1 : ℕ) = d + 1 by omega]
  have hL1 : Nat.Coprime (2 ^ (b + 2) * 3 ^ (d + 2)) (13 ^ (f + 1)) :=
    Nat.Coprime.mul_left
      (((by norm_num : Nat.Coprime 2 13).pow_right (f + 1)).pow_left (b + 2))
      (((by norm_num : Nat.Coprime 3 13).pow_right (f + 1)).pow_left (d + 2))
  have hL2 : Nat.Coprime (2 ^ (b + 2)) (3 ^ (d + 2)) :=
    ((by norm_num : Nat.Coprime 2 3).pow_right (d + 2)).pow_left (b + 2)
  have hR1 : Nat.Coprime (2 ^ (b + 1) * 3 ^ (d + 1) * 7) (13 ^ (f + 1)) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (((by norm_num : Nat.Coprime 2 13).pow_right (f + 1)).pow_left (b + 1))
        (((by norm_num : Nat.Coprime 3 13).pow_right (f + 1)).pow_left (d + 1)))
      ((by norm_num : Nat.Coprime 7 13).pow_right (f + 1))
  have hR2 : Nat.Coprime (2 ^ (b + 1) * 3 ^ (d + 1)) 7 :=
    Nat.Coprime.mul_left
      ((by norm_num : Nat.Coprime 2 7).pow_left (b + 1))
      ((by norm_num : Nat.Coprime 3 7).pow_left (d + 1))
  have hR3 : Nat.Coprime (2 ^ (b + 1)) (3 ^ (d + 1)) :=
    ((by norm_num : Nat.Coprime 2 3).pow_right (d + 1)).pow_left (b + 1)
  rw [Nat.totient_mul hL1, Nat.totient_mul hL2,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < d + 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by omega : 0 < f + 1),
    Nat.totient_mul hR1, Nat.totient_mul hR2, Nat.totient_mul hR3,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < d + 1),
    Nat.totient_prime (by norm_num : Nat.Prime 7),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by omega : 0 < f + 1),
    show (b + 2 - 1 : ℕ) = b + 1 by omega,
    show (d + 2 - 1 : ℕ) = d + 1 by omega,
    show (f + 1 - 1 : ℕ) = f by omega,
    show (b + 1 - 1 : ℕ) = b by omega,
    show (d + 1 - 1 : ℕ) = d by omega,
    pow_succ (2 : ℕ) b,
    pow_succ (3 : ℕ) d]
  ring

/-- G8 (R4', 7|x, e=1): phi(2^a*3^c*7^g*13) = phi(2^(a+2)*3^(c+1)*7^g),
a >= 2, c >= 1, g >= 1. All of T's primes (2,3,7) are fully-valued in B. -/
lemma phi_g8 (a c g : ℕ) (ha : 2 ≤ a) (hc : 1 ≤ c) (hg : 1 ≤ g) :
    Nat.totient (2 ^ a * 3 ^ c * 7 ^ g * 13)
      = Nat.totient (2 ^ (a + 2) * 3 ^ (c + 1) * 7 ^ g) := by
  obtain ⟨b, hb⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  subst hb
  subst hd
  subst hh
  rw [show (b + 2 + 2 : ℕ) = b + 4 by omega,
    show (d + 1 + 1 : ℕ) = d + 2 by omega]
  have hL1 : Nat.Coprime (2 ^ (b + 2) * 3 ^ (d + 1) * 7 ^ (h + 1)) 13 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        ((by norm_num : Nat.Coprime 2 13).pow_left (b + 2))
        ((by norm_num : Nat.Coprime 3 13).pow_left (d + 1)))
      ((by norm_num : Nat.Coprime 7 13).pow_left (h + 1))
  have hL2 : Nat.Coprime (2 ^ (b + 2) * 3 ^ (d + 1)) (7 ^ (h + 1)) :=
    Nat.Coprime.mul_left
      (((by norm_num : Nat.Coprime 2 7).pow_right (h + 1)).pow_left (b + 2))
      (((by norm_num : Nat.Coprime 3 7).pow_right (h + 1)).pow_left (d + 1))
  have hL3 : Nat.Coprime (2 ^ (b + 2)) (3 ^ (d + 1)) :=
    ((by norm_num : Nat.Coprime 2 3).pow_right (d + 1)).pow_left (b + 2)
  have hR1 : Nat.Coprime (2 ^ (b + 4) * 3 ^ (d + 2)) (7 ^ (h + 1)) :=
    Nat.Coprime.mul_left
      (((by norm_num : Nat.Coprime 2 7).pow_right (h + 1)).pow_left (b + 4))
      (((by norm_num : Nat.Coprime 3 7).pow_right (h + 1)).pow_left (d + 2))
  have hR2 : Nat.Coprime (2 ^ (b + 4)) (3 ^ (d + 2)) :=
    ((by norm_num : Nat.Coprime 2 3).pow_right (d + 2)).pow_left (b + 4)
  rw [Nat.totient_mul hL1, Nat.totient_mul hL2, Nat.totient_mul hL3,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < d + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by omega : 0 < h + 1),
    Nat.totient_prime (by norm_num : Nat.Prime 13),
    Nat.totient_mul hR1, Nat.totient_mul hR2,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 4),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < d + 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by omega : 0 < h + 1),
    show (b + 2 - 1 : ℕ) = b + 1 by omega,
    show (d + 1 - 1 : ℕ) = d by omega,
    show (h + 1 - 1 : ℕ) = h by omega,
    show (b + 4 - 1 : ℕ) = b + 3 by omega,
    show (d + 2 - 1 : ℕ) = d + 1 by omega,
    show (b + 3 : ℕ) = b + 1 + 2 by omega,
    pow_add (2 : ℕ) (b + 1) 2,
    show (2 : ℕ) ^ 2 = 4 by norm_num,
    pow_succ (2 : ℕ) b,
    pow_succ (3 : ℕ) d]
  ring

/-- G9 (R4', 7|x, e=2): the S1-core lift phi(13^2) = phi(157) = 156 under
the fully-valued 2^a*3^c*7^g prefix, a >= 1, c >= 1, g >= 1. -/
lemma phi_g9 (a c g : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hg : 1 ≤ g) :
    Nat.totient (2 ^ a * 3 ^ c * 7 ^ g * 13 ^ 2)
      = Nat.totient (2 ^ a * 3 ^ c * 7 ^ g * 157) := by
  obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  subst hb
  subst hd
  subst hh
  have hP1 : Nat.Coprime (2 ^ (b + 1) * 3 ^ (d + 1) * 7 ^ (h + 1)) (13 ^ 2) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        ((by norm_num : Nat.Coprime 2 (13 ^ 2)).pow_left (b + 1))
        ((by norm_num : Nat.Coprime 3 (13 ^ 2)).pow_left (d + 1)))
      ((by norm_num : Nat.Coprime 7 (13 ^ 2)).pow_left (h + 1))
  have hP2 : Nat.Coprime (2 ^ (b + 1) * 3 ^ (d + 1)) (7 ^ (h + 1)) :=
    Nat.Coprime.mul_left
      (((by norm_num : Nat.Coprime 2 7).pow_right (h + 1)).pow_left (b + 1))
      (((by norm_num : Nat.Coprime 3 7).pow_right (h + 1)).pow_left (d + 1))
  have hP3 : Nat.Coprime (2 ^ (b + 1)) (3 ^ (d + 1)) :=
    ((by norm_num : Nat.Coprime 2 3).pow_right (d + 1)).pow_left (b + 1)
  have hQ1 : Nat.Coprime (2 ^ (b + 1) * 3 ^ (d + 1) * 7 ^ (h + 1)) 157 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        ((by norm_num : Nat.Coprime 2 157).pow_left (b + 1))
        ((by norm_num : Nat.Coprime 3 157).pow_left (d + 1)))
      ((by norm_num : Nat.Coprime 7 157).pow_left (h + 1))
  rw [Nat.totient_mul hP1, Nat.totient_mul hP2, Nat.totient_mul hP3,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < d + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by omega : 0 < h + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 2),
    Nat.totient_mul hQ1, Nat.totient_mul hP2, Nat.totient_mul hP3,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < d + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by omega : 0 < h + 1),
    Nat.totient_prime (by norm_num : Nat.Prime 157),
    show (b + 1 - 1 : ℕ) = b by omega,
    show (d + 1 - 1 : ℕ) = d by omega,
    show (h + 1 - 1 : ℕ) = h by omega,
    show (2 - 1 : ℕ) = 1 by omega,
    pow_one (13 : ℕ)]

/-- G7 (R4', 7|x, e=3): phi(2^a*3^c*7^g*13^3) =
phi(2^(a-2)*3^(c-1)*7^g*13^2*157), a >= 3, c >= 2, g >= 1. The 157 is the
world-never-prime; 13^2 in T is within B's full 13^3 valuation. -/
lemma phi_g7 (a c g : ℕ) (ha : 3 ≤ a) (hc : 2 ≤ c) (hg : 1 ≤ g) :
    Nat.totient (2 ^ a * 3 ^ c * 7 ^ g * 13 ^ 3)
      = Nat.totient (2 ^ (a - 2) * 3 ^ (c - 1) * 7 ^ g * 13 ^ 2 * 157) := by
  obtain ⟨b, hb⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  subst hb
  subst hd
  subst hh
  rw [show (b + 3 - 2 : ℕ) = b + 1 by omega,
    show (d + 2 - 1 : ℕ) = d + 1 by omega]
  have hL1 : Nat.Coprime (2 ^ (b + 3) * 3 ^ (d + 2) * 7 ^ (h + 1)) (13 ^ 3) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        ((by norm_num : Nat.Coprime 2 (13 ^ 3)).pow_left (b + 3))
        ((by norm_num : Nat.Coprime 3 (13 ^ 3)).pow_left (d + 2)))
      ((by norm_num : Nat.Coprime 7 (13 ^ 3)).pow_left (h + 1))
  have hL2 : Nat.Coprime (2 ^ (b + 3) * 3 ^ (d + 2)) (7 ^ (h + 1)) :=
    Nat.Coprime.mul_left
      (((by norm_num : Nat.Coprime 2 7).pow_right (h + 1)).pow_left (b + 3))
      (((by norm_num : Nat.Coprime 3 7).pow_right (h + 1)).pow_left (d + 2))
  have hL3 : Nat.Coprime (2 ^ (b + 3)) (3 ^ (d + 2)) :=
    ((by norm_num : Nat.Coprime 2 3).pow_right (d + 2)).pow_left (b + 3)
  have hR1 : Nat.Coprime (2 ^ (b + 1) * 3 ^ (d + 1) * 7 ^ (h + 1) * 13 ^ 2) 157 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          ((by norm_num : Nat.Coprime 2 157).pow_left (b + 1))
          ((by norm_num : Nat.Coprime 3 157).pow_left (d + 1)))
        ((by norm_num : Nat.Coprime 7 157).pow_left (h + 1)))
      ((by norm_num : Nat.Coprime 13 157).pow_left 2)
  have hR2 : Nat.Coprime (2 ^ (b + 1) * 3 ^ (d + 1) * 7 ^ (h + 1)) (13 ^ 2) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        ((by norm_num : Nat.Coprime 2 (13 ^ 2)).pow_left (b + 1))
        ((by norm_num : Nat.Coprime 3 (13 ^ 2)).pow_left (d + 1)))
      ((by norm_num : Nat.Coprime 7 (13 ^ 2)).pow_left (h + 1))
  have hR3 : Nat.Coprime (2 ^ (b + 1) * 3 ^ (d + 1)) (7 ^ (h + 1)) :=
    Nat.Coprime.mul_left
      (((by norm_num : Nat.Coprime 2 7).pow_right (h + 1)).pow_left (b + 1))
      (((by norm_num : Nat.Coprime 3 7).pow_right (h + 1)).pow_left (d + 1))
  have hR4 : Nat.Coprime (2 ^ (b + 1)) (3 ^ (d + 1)) :=
    ((by norm_num : Nat.Coprime 2 3).pow_right (d + 1)).pow_left (b + 1)
  rw [Nat.totient_mul hL1, Nat.totient_mul hL2, Nat.totient_mul hL3,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 3),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < d + 2),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by omega : 0 < h + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 3),
    Nat.totient_mul hR1, Nat.totient_mul hR2, Nat.totient_mul hR3,
    Nat.totient_mul hR4,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < b + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < d + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by omega : 0 < h + 1),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 2),
    Nat.totient_prime (by norm_num : Nat.Prime 157),
    show (b + 3 - 1 : ℕ) = b + 2 by omega,
    show (d + 2 - 1 : ℕ) = d + 1 by omega,
    show (h + 1 - 1 : ℕ) = h by omega,
    show (3 - 1 : ℕ) = 2 by omega,
    show (b + 1 - 1 : ℕ) = b by omega,
    show (d + 1 - 1 : ℕ) = d by omega,
    show (2 - 1 : ℕ) = 1 by omega,
    pow_one (13 : ℕ),
    show (b + 2 : ℕ) = b + 1 + 1 by omega,
    pow_add (2 : ℕ) (b + 1) 1,
    show (2 : ℕ) ^ 1 = 2 by norm_num,
    pow_succ (2 : ℕ) b,
    pow_succ (3 : ℕ) d]
  ring

end OMA.T405PhiProbe
