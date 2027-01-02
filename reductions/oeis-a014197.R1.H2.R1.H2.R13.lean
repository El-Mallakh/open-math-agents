import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R12
import Mathlib

/-!
# R13 for oeis-a014197.R1.H2.R1.H2: the 7-split of R4' + the R2corner kill
# (t405)

Credit: @El-Mallakh.

Three moves on top of R12 (t404):

1. R2CORNER KILL (G1). The residual R2corner = [2029^2|x, ¬24337, ¬13^4,
   13^3||x, 157||x, 4|x, ¬3|x, 49|x] closes UNIFORMLY in k = v7(x) >= 2
   via the NEW family
   G1: phi(2^a * 7^k * 13^3 * 157) = phi(2^(a-1) * 3 * 7^k * 13^3 * 157)
   (a >= 2, k >= 2) - the twin's 3 is the world-never-prime (¬3|x), so
   the cofactor discipline (T's primes fully-valued in B, or world-excluded)
   holds with NO gate.

2. R4' 7-SPLIT. The t405 probes proved the 7-introducing families
   (F11/G6/F10a/F10b) are safe exactly when 7 ∤ x (the 7 in T must not
   divide the cofactor C - C's primes are x's primes). For 7|x, fold
   g = v7(x) >= 1 into B and use NEW families:
   G8: phi(2^a * 3^c * 7^g * 13) = phi(2^(a+2) * 3^(c+1) * 7^g)
       (a >= 2, c >= 1, g >= 1) - the e=1 world;
   G9: phi(2^a * 3^c * 7^g * 13^2) = phi(2^a * 3^c * 7^g * 157)
       (a >= 1, c >= 1, g >= 1) - the S1-core lift phi(13^2) = phi(157),
       closes the WHOLE e=2 world (absorbs the old G14 cell c=1);
   G7: phi(2^a * 3^c * 7^g * 13^3) =
       phi(2^(a-2) * 3^(c-1) * 7^g * 13^2 * 157)
       (a >= 3, c >= 2, g >= 1) - the 157 is world-excluded, the 13^2 in
       T sits inside B's full 13^3 valuation.
   Together with F3 (c=1) and the UNIFIED F11 (a >= 2, c >= 2 - absorbs
   G6/F10a/F10b) on the 7∤x side, R4' closes everywhere except the honest
   residual R4'' = [2029^2|x, ¬24337, ¬13^4, 13^3|x, 3|x, ¬157, 4|x,
   7|x, (¬8|x ∨ ¬9|x)] - the (a=2 ∨ c=1) corner of the e=3 7|x world,
   where every safe-prime twin was hunted and is dead (157/24337 poison
   the 13-exponent, 19/37 are not world-excluded so they may divide C).

3. HthirteenDeep7: the stub drops from TEN disjuncts to NINE: R2corner
   is GONE; R4' sharpens to R4''. R3corner is UNCHANGED (the t405 probes
   G4/G5 use 19/37 - not world-excluded, same cofactor-discipline failure
   that parked R1'; a safe-prime hunt for the (v2=2, v3>=3) corner found
   nothing: 13/157/24337 poison the 13-exponent or the 2-exponent, and
   2^j/3^d twins are circular).

All phi identities probe-verified as exact integers BEFORE this file
(.oma/scratch/t405_families_final.py, ZERO failures) AND kernel-verified
in .oma/scratch/t405_phi_probe.lean (RC=0, zero warnings, 3 rounds).
-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R13

open OMA.R_oeis_a014197_R1_H2_R1_H2_R6 (swap_general)

set_option linter.style.haveILetI false

/-! ### The six NEW totient-twin families (probe-verified + kernel-verified) -/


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

/-! ### The R2corner kill: G1 in full padicValNat plumbing -/

set_option maxHeartbeats 800000 in
/-- swapR2corner: the residual R2corner world [2029^2|x, ¬24337, ¬13^4,
13^3||x, 157||x, 4|x, ¬3|x, 49|x] always has a partner, via G1
phi(2^a·7^k·13³·157) = phi(2^(a-1)·3·7^k·13³·157) - the twin's 3 is the
world-never-prime. Uniform in k = v7(x) >= 2 (49|x). -/
lemma swapR2corner (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h49 : 49 ∣ x)
    (h3n : ¬ 3 ∣ x) (h13tu : 13 ^ 3 ∣ x) (h13qu : ¬ 13 ^ 4 ∣ x)
    (h157 : 157 ∣ x) (h157cu : ¬ 157 ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have ha2 : 2 ≤ padicValNat 2 x := (padicValNat_dvd_iff_le (p := 2) hx0).mp h4
  have hk2 : 2 ≤ padicValNat 7 x :=
    (padicValNat_dvd_iff_le (p := 7) hx0).mp (show 7 ^ 2 ∣ x from h49)
  have hp2 : 2 ^ padicValNat 2 x ∣ x := pow_padicValNat_dvd
  obtain ⟨C1, hC1⟩ := hp2
  have h2C1 : ¬ 2 ∣ C1 := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact pow_succ_padicValNat_not_dvd (p := 2) hx0
      ⟨u, by
        conv_lhs => rw [hC1, hu]
        rw [pow_succ']
        ring⟩
  have hp7 : 7 ^ padicValNat 7 x ∣ x := pow_padicValNat_dvd
  have hc72 : Nat.Coprime (7 ^ padicValNat 7 x) (2 ^ padicValNat 2 x) :=
    ((by norm_num : Nat.Coprime 7 2).pow_left _).pow_right _
  have h7d1 : 7 ^ padicValNat 7 x ∣ C1 :=
    hc72.dvd_of_dvd_mul_left (by rw [← hC1]; exact hp7)
  obtain ⟨C2, hC2⟩ := h7d1
  have h7C2 : ¬ 7 ∣ C2 := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact pow_succ_padicValNat_not_dvd (p := 7) hx0
      ⟨2 ^ padicValNat 2 x * u, by
        conv_lhs => rw [hC1, hC2, hu]
        rw [pow_succ' (7 : ℕ)]
        ring⟩
  have hc132 : Nat.Coprime (13 ^ 3) (2 ^ padicValNat 2 x) :=
    ((by norm_num : Nat.Coprime 13 2).pow_left 3).pow_right _
  have h13d1 : 13 ^ 3 ∣ C1 :=
    hc132.dvd_of_dvd_mul_left (by rw [← hC1]; exact h13tu)
  have hc133 : Nat.Coprime (13 ^ 3) (7 ^ padicValNat 7 x) :=
    ((by norm_num : Nat.Coprime 13 7).pow_left 3).pow_right _
  have h13d2 : 13 ^ 3 ∣ C2 :=
    hc133.dvd_of_dvd_mul_left (by rw [← hC2]; exact h13d1)
  obtain ⟨C3, hC3⟩ := h13d2
  have h13C3 : ¬ 13 ∣ C3 := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13qu ⟨2 ^ padicValNat 2 x * 7 ^ padicValNat 7 x * u, by
      conv_lhs => rw [hC1, hC2, hC3, hu]
      rw [show (13 : ℕ) ^ 4 = 13 ^ 3 * 13 by ring]
      ring⟩
  have hc1572 : Nat.Coprime 157 (2 ^ padicValNat 2 x) :=
    (by norm_num : Nat.Coprime 157 2).pow_right _
  have h157d1 : 157 ∣ C1 :=
    hc1572.dvd_of_dvd_mul_left (by rw [← hC1]; exact h157)
  have hc1573 : Nat.Coprime 157 (7 ^ padicValNat 7 x) :=
    (by norm_num : Nat.Coprime 157 7).pow_right _
  have h157d2 : 157 ∣ C2 :=
    hc1573.dvd_of_dvd_mul_left (by rw [← hC2]; exact h157d1)
  have hc15713 : Nat.Coprime 157 (13 ^ 3) :=
    (by norm_num : Nat.Coprime 157 13).pow_right 3
  have h157C3 : 157 ∣ C3 :=
    hc15713.dvd_of_dvd_mul_left (by rw [← hC3]; exact h157d2)
  obtain ⟨C, hC4⟩ := h157C3
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157cu ⟨2 ^ padicValNat 2 x * 7 ^ padicValNat 7 x * 13 ^ 3 * u, by
      conv_lhs => rw [hC1, hC2, hC3, hC4, hu]
      rw [show (157 : ℕ) ^ 2 = 157 * 157 by ring]
      ring⟩
  have h2C2 : ¬ 2 ∣ C2 :=
    fun h => h2C1 (by rw [hC2]; exact dvd_mul_of_dvd_right h _)
  have h2C3 : ¬ 2 ∣ C3 :=
    fun h => h2C2 (by rw [hC3]; exact dvd_mul_of_dvd_right h _)
  have h2C : ¬ 2 ∣ C :=
    fun h => h2C3 (by rw [hC4]; exact dvd_mul_of_dvd_right h _)
  have h7C3 : ¬ 7 ∣ C3 :=
    fun h => h7C2 (by rw [hC3]; exact dvd_mul_of_dvd_right h _)
  have h7C : ¬ 7 ∣ C :=
    fun h => h7C3 (by rw [hC4]; exact dvd_mul_of_dvd_right h _)
  have h13C : ¬ 13 ∣ C :=
    fun h => h13C3 (by rw [hC4]; exact dvd_mul_of_dvd_right h _)
  have hxC : x = 2 ^ padicValNat 2 x * 7 ^ padicValNat 7 x * 13 ^ 3 * 157 * C := by
    conv_lhs => rw [hC1, hC2, hC3, hC4]
    ring
  have h3C : ¬ 3 ∣ C :=
    fun h => h3n (by rw [hxC]; exact dvd_mul_of_dvd_right h _)
  have hcB : Nat.Coprime
      (2 ^ padicValNat 2 x * 7 ^ padicValNat 7 x * 13 ^ 3 * 157) C :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
          (((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C).pow_left _))
        (((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C).pow_left _))
      ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C)
  have hcT : Nat.Coprime
      (2 ^ (padicValNat 2 x - 1) * 3 * 7 ^ padicValNat 7 x * 13 ^ 3 * 157) C :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (Nat.Coprime.mul_left
            (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
            ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C))
          (((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C).pow_left _))
        (((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C).pow_left _))
      ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C)
  have hphi : Nat.totient (2 ^ padicValNat 2 x * 7 ^ padicValNat 7 x * 13 ^ 3 * 157)
      = Nat.totient (2 ^ (padicValNat 2 x - 1) * 3 * 7 ^ padicValNat 7 x * 13 ^ 3 * 157) :=
    phi_g1 (padicValNat 2 x) (padicValNat 7 x) ha2 hk2
  have hne : 2 ^ (padicValNat 2 x - 1) * 3 * 7 ^ padicValNat 7 x * 13 ^ 3 * 157
      ≠ 2 ^ padicValNat 2 x * 7 ^ padicValNat 7 x * 13 ^ 3 * 157 := by
    intro h
    have e1 : (2 : ℕ) ^ padicValNat 2 x = 2 ^ (padicValNat 2 x - 1) * 2 := by
      rw [← Nat.sub_add_cancel (Nat.le_of_succ_le ha2), pow_add]
      norm_num
    rw [e1] at h
    have h2 : (2 ^ (padicValNat 2 x - 1) * 7 ^ padicValNat 7 x * 13 ^ 3 * 157) * 3
        = (2 ^ (padicValNat 2 x - 1) * 7 ^ padicValNat 7 x * 13 ^ 3 * 157) * 2 := by
      have := h
      ring_nf at this ⊢
      exact this
    have h3 := Nat.mul_left_cancel
      (by positivity :
        0 < 2 ^ (padicValNat 2 x - 1) * 7 ^ padicValNat 7 x * 13 ^ 3 * 157) h2
    norm_num at h3
  exact swap_general
    x (2 ^ padicValNat 2 x * 7 ^ padicValNat 7 x * 13 ^ 3 * 157)
    (2 ^ (padicValNat 2 x - 1) * 3 * 7 ^ padicValNat 7 x * 13 ^ 3 * 157)
    C hxC hx hcB hcT hphi hne

/-! ### The R4' 7-split: F3/F11 on the 7-free side, G8/G9/G7 on the 7|x side -/

set_option maxHeartbeats 1600000 in
/-- swapR4: the R4' world [2029^2|x, ¬24337, ¬13^4, 13|x, 3|x, ¬157, 4|x]
always has a partner, UNLESS it lands in the honest residual
R4'' = [7|x, 13^3|x, (¬8|x ∨ ¬9|x)] (the (v2=2 ∨ v3=1) corner of the
e=3, 7|x world, where every safe-prime twin is dead). -/
lemma swapR4 (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h3 : 3 ∣ x) (h13 : 13 ∣ x)
    (h13qu : ¬ 13 ^ 4 ∣ x) (h157n : ¬ 157 ∣ x) :
    (∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient)
      ∨ (7 ∣ x ∧ 13 ^ 3 ∣ x ∧ (¬ 8 ∣ x ∨ ¬ 9 ∣ x)) := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have ha2 : 2 ≤ padicValNat 2 x := (padicValNat_dvd_iff_le (p := 2) hx0).mp h4
  have hc1 : 1 ≤ padicValNat 3 x := (padicValNat_dvd_iff_le (p := 3) hx0).mp h3
  have he1 : 1 ≤ padicValNat 13 x := (padicValNat_dvd_iff_le (p := 13) hx0).mp h13
  have hnot4 : ¬ (4 ≤ padicValNat 13 x) :=
    (padicValNat_dvd_iff_le (p := 13) hx0).not.mp h13qu
  have he3 : padicValNat 13 x ≤ 3 :=
    Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot4)
  -- extraction: 2, 3, 13, 7 (g may be 0), then C
  have hp2 : 2 ^ padicValNat 2 x ∣ x := pow_padicValNat_dvd
  obtain ⟨C1, hC1⟩ := hp2
  have h2C1 : ¬ 2 ∣ C1 := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact pow_succ_padicValNat_not_dvd (p := 2) hx0
      ⟨u, by
        conv_lhs => rw [hC1, hu]
        rw [pow_succ']
        ring⟩
  have hp3 : 3 ^ padicValNat 3 x ∣ x := pow_padicValNat_dvd
  have hc32 : Nat.Coprime (3 ^ padicValNat 3 x) (2 ^ padicValNat 2 x) :=
    ((by norm_num : Nat.Coprime 3 2).pow_left _).pow_right _
  have hp3d1 : 3 ^ padicValNat 3 x ∣ 2 ^ padicValNat 2 x * C1 := by
    rw [← hC1]
    exact hp3
  have hp3C1 : 3 ^ padicValNat 3 x ∣ C1 :=
    hc32.dvd_of_dvd_mul_left hp3d1
  obtain ⟨C2, hC2⟩ := hp3C1
  have h3C2 : ¬ 3 ∣ C2 := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact pow_succ_padicValNat_not_dvd (p := 3) hx0
      ⟨2 ^ padicValNat 2 x * u, by
        conv_lhs => rw [hC1, hC2, hu]
        rw [pow_succ' (3 : ℕ)]
        ring⟩
  have hc132 : Nat.Coprime (13 ^ padicValNat 13 x) (2 ^ padicValNat 2 x) :=
    ((by norm_num : Nat.Coprime 13 2).pow_left _).pow_right _
  have h13d1 : 13 ^ padicValNat 13 x ∣ C1 :=
    hc132.dvd_of_dvd_mul_left (by rw [← hC1]; exact pow_padicValNat_dvd (p := 13))
  have hc133 : Nat.Coprime (13 ^ padicValNat 13 x) (3 ^ padicValNat 3 x) :=
    ((by norm_num : Nat.Coprime 13 3).pow_left _).pow_right _
  have h13d2 : 13 ^ padicValNat 13 x ∣ C2 :=
    hc133.dvd_of_dvd_mul_left (by rw [← hC2]; exact h13d1)
  obtain ⟨C3, hC3⟩ := h13d2
  have h13C3 : ¬ 13 ∣ C3 := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact Nat.not_succ_le_self (padicValNat 13 x)
      ((padicValNat_dvd_iff_le (p := 13) hx0).mp
        ⟨2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * u, by
          conv_lhs => rw [hC1, hC2, hC3, hu]
          rw [pow_succ' (13 : ℕ)]
          ring⟩)
  have hc72 : Nat.Coprime (7 ^ padicValNat 7 x) (2 ^ padicValNat 2 x) :=
    ((by norm_num : Nat.Coprime 7 2).pow_left _).pow_right _
  have h7d1 : 7 ^ padicValNat 7 x ∣ C1 :=
    hc72.dvd_of_dvd_mul_left (by rw [← hC1]; exact pow_padicValNat_dvd (p := 7))
  have hc73 : Nat.Coprime (7 ^ padicValNat 7 x) (3 ^ padicValNat 3 x) :=
    ((by norm_num : Nat.Coprime 7 3).pow_left _).pow_right _
  have h7d2 : 7 ^ padicValNat 7 x ∣ C2 :=
    hc73.dvd_of_dvd_mul_left (by rw [← hC2]; exact h7d1)
  have hc713 : Nat.Coprime (7 ^ padicValNat 7 x) (13 ^ padicValNat 13 x) :=
    ((by norm_num : Nat.Coprime 7 13).pow_left _).pow_right _
  have h7d3 : 7 ^ padicValNat 7 x ∣ C3 :=
    hc713.dvd_of_dvd_mul_left (by rw [← hC3]; exact h7d2)
  obtain ⟨C, hC4⟩ := h7d3
  have h7C : ¬ 7 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact pow_succ_padicValNat_not_dvd (p := 7) hx0
      ⟨2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 13 ^ padicValNat 13 x * u, by
        conv_lhs => rw [hC1, hC2, hC3, hC4, hu]
        rw [pow_succ' (7 : ℕ)]
        ring⟩
  have h2C2 : ¬ 2 ∣ C2 :=
    fun h => h2C1 (by rw [hC2]; exact dvd_mul_of_dvd_right h _)
  have h2C3 : ¬ 2 ∣ C3 :=
    fun h => h2C2 (by rw [hC3]; exact dvd_mul_of_dvd_right h _)
  have h2C : ¬ 2 ∣ C :=
    fun h => h2C3 (by rw [hC4]; exact dvd_mul_of_dvd_right h _)
  have h3C3 : ¬ 3 ∣ C3 :=
    fun h => h3C2 (by rw [hC3]; exact dvd_mul_of_dvd_right h _)
  have h3C : ¬ 3 ∣ C :=
    fun h => h3C3 (by rw [hC4]; exact dvd_mul_of_dvd_right h _)
  have h13C : ¬ 13 ∣ C :=
    fun h => h13C3 (by rw [hC4]; exact dvd_mul_of_dvd_right h _)
  have hxC : x = 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x *
      7 ^ padicValNat 7 x * 13 ^ padicValNat 13 x * C := by
    conv_lhs => rw [hC1, hC2, hC3, hC4]
    ring
  have hCx : C ∣ x :=
    ⟨2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 7 ^ padicValNat 7 x *
      13 ^ padicValNat 13 x, by
      conv_lhs => rw [hxC]
      simp only [mul_assoc, mul_comm]⟩
  have h157C : ¬ 157 ∣ C := fun h => h157n (dvd_trans h hCx)
  have hcB : Nat.Coprime
      (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 7 ^ padicValNat 7 x *
        13 ^ padicValNat 13 x) C :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
          (((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C).pow_left _))
        (((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C).pow_left _))
      (((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C).pow_left _)
  by_cases h7 : 7 ∣ x
  · -- 7|x branch: g >= 1; G8 (e=1), G9 (e=2), G7 (e=3 with a>=3, c>=2), residual
    have hg1 : 1 ≤ padicValNat 7 x := (padicValNat_dvd_iff_le (p := 7) hx0).mp h7
    by_cases h13sq : 13 ^ 2 ∣ x
    · by_cases h13cu : 13 ^ 3 ∣ x
      · -- e = 3: G7 when a >= 3 and c >= 2; else the honest residual R4''
        by_cases h8 : 8 ∣ x
        · by_cases h9 : 9 ∣ x
          · have ha3 : 3 ≤ padicValNat 2 x :=
              (padicValNat_dvd_iff_le (p := 2) hx0).mp (show 2 ^ 3 ∣ x from h8)
            have hc2 : 2 ≤ padicValNat 3 x :=
              (padicValNat_dvd_iff_le (p := 3) hx0).mp (show 3 ^ 2 ∣ x from h9)
            have he3' : 3 ≤ padicValNat 13 x :=
              (padicValNat_dvd_iff_le (p := 13) hx0).mp h13cu
            have hpv13 : padicValNat 13 x = 3 := Nat.le_antisymm he3 he3'
            rw [hpv13] at hxC hcB
            have hphi := phi_g7 (padicValNat 2 x) (padicValNat 3 x)
              (padicValNat 7 x) ha3 hc2 hg1
            have hcT : Nat.Coprime
                (2 ^ (padicValNat 2 x - 2) * 3 ^ (padicValNat 3 x - 1) *
                  7 ^ padicValNat 7 x * 13 ^ 2 * 157) C :=
              Nat.Coprime.mul_left
                (Nat.Coprime.mul_left
                  (Nat.Coprime.mul_left
                    (Nat.Coprime.mul_left
                      (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
                      (((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C).pow_left _))
                    (((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C).pow_left _))
                  (((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C).pow_left _))
                ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C)
            have hne : 2 ^ (padicValNat 2 x - 2) * 3 ^ (padicValNat 3 x - 1) *
                7 ^ padicValNat 7 x * 13 ^ 2 * 157
                ≠ 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x *
                  7 ^ padicValNat 7 x * 13 ^ 3 := by
              intro h
              have e1 : (2 : ℕ) ^ padicValNat 2 x =
                  2 ^ (padicValNat 2 x - 2) * 4 := by
                rw [← Nat.sub_add_cancel (Nat.le_of_succ_le ha3), pow_add]
                norm_num
              have e2 : (3 : ℕ) ^ padicValNat 3 x =
                  3 ^ (padicValNat 3 x - 1) * 3 := by
                rw [← Nat.sub_add_cancel (Nat.le_of_succ_le hc2), pow_add]
                norm_num
              have e3 : (13 : ℕ) ^ 3 = 13 ^ 2 * 13 := by
                rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add]
                norm_num
              rw [e1, e2, e3] at h
              have h2 : (2 ^ (padicValNat 2 x - 2) * 3 ^ (padicValNat 3 x - 1) *
                  7 ^ padicValNat 7 x * 13 ^ 2) * 157
                  = (2 ^ (padicValNat 2 x - 2) * 3 ^ (padicValNat 3 x - 1) *
                    7 ^ padicValNat 7 x * 13 ^ 2) * 156 := by
                have := h
                ring_nf at this ⊢
                exact this
              have h3 := Nat.mul_left_cancel
                (by positivity :
                  0 < 2 ^ (padicValNat 2 x - 2) * 3 ^ (padicValNat 3 x - 1) *
                    7 ^ padicValNat 7 x * 13 ^ 2) h2
              norm_num at h3
            exact Or.inl (swap_general
              x (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x *
                7 ^ padicValNat 7 x * 13 ^ 3)
              (2 ^ (padicValNat 2 x - 2) * 3 ^ (padicValNat 3 x - 1) *
                7 ^ padicValNat 7 x * 13 ^ 2 * 157)
              C hxC hx hcB hcT hphi hne)
          · exact Or.inr ⟨h7, h13cu, Or.inr h9⟩
        · exact Or.inr ⟨h7, h13cu, Or.inl h8⟩
      · -- e = 2: G9 (the S1-core lift) - the whole e=2 world
        have h2le : 2 ≤ padicValNat 13 x :=
          (padicValNat_dvd_iff_le (p := 13) hx0).mp h13sq
        have hnot3 : ¬ (3 ≤ padicValNat 13 x) :=
          (padicValNat_dvd_iff_le (p := 13) hx0).not.mp h13cu
        have hpv13 : padicValNat 13 x = 2 :=
          Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot3)) h2le
        rw [hpv13] at hxC hcB
        have hphi := phi_g9 (padicValNat 2 x) (padicValNat 3 x)
          (padicValNat 7 x) (by omega : 1 ≤ padicValNat 2 x) hc1 hg1
        have hcT : Nat.Coprime
            (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 7 ^ padicValNat 7 x * 157) C :=
          Nat.Coprime.mul_left
            (Nat.Coprime.mul_left
              (Nat.Coprime.mul_left
                (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
                (((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C).pow_left _))
              (((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C).pow_left _))
            ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C)
        have hne : 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x *
            7 ^ padicValNat 7 x * 157
            ≠ 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x *
              7 ^ padicValNat 7 x * 13 ^ 2 := by
          intro h
          have h2 : (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x *
              7 ^ padicValNat 7 x) * 157
              = (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x *
                7 ^ padicValNat 7 x) * 13 ^ 2 := by
            have := h
            ring_nf at this ⊢
            exact this
          have h3 := Nat.mul_left_cancel
            (by positivity :
              0 < 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 7 ^ padicValNat 7 x) h2
          norm_num at h3
        exact Or.inl (swap_general
          x (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x *
            7 ^ padicValNat 7 x * 13 ^ 2)
          (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 7 ^ padicValNat 7 x * 157)
          C hxC hx hcB hcT hphi hne)
    · -- e = 1: G8
      have hnot2 : ¬ (2 ≤ padicValNat 13 x) :=
        (padicValNat_dvd_iff_le (p := 13) hx0).not.mp h13sq
      have hpv13 : padicValNat 13 x = 1 :=
        Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot2)) he1
      rw [hpv13] at hxC hcB
      simp only [pow_one] at hxC hcB
      have hphi := phi_g8 (padicValNat 2 x) (padicValNat 3 x)
        (padicValNat 7 x) ha2 hc1 hg1
      have hcT : Nat.Coprime
          (2 ^ (padicValNat 2 x + 2) * 3 ^ (padicValNat 3 x + 1) *
            7 ^ padicValNat 7 x) C :=
        Nat.Coprime.mul_left
          (Nat.Coprime.mul_left
            (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
            (((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C).pow_left _))
          (((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C).pow_left _)
      have hne : 2 ^ (padicValNat 2 x + 2) * 3 ^ (padicValNat 3 x + 1) *
          7 ^ padicValNat 7 x
          ≠ 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 7 ^ padicValNat 7 x * 13 := by
        intro h
        have e1 : (2 : ℕ) ^ (padicValNat 2 x + 2) =
            2 ^ padicValNat 2 x * 4 := by
          rw [pow_add]
          norm_num
        have e2 : (3 : ℕ) ^ (padicValNat 3 x + 1) =
            3 ^ padicValNat 3 x * 3 := by
          rw [pow_add]
          norm_num
        rw [e1, e2] at h
        have h2 : (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x *
            7 ^ padicValNat 7 x) * 12
            = (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x *
              7 ^ padicValNat 7 x) * 13 := by
          have := h
          ring_nf at this ⊢
          exact this
        have h3 := Nat.mul_left_cancel
          (by positivity :
            0 < 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 7 ^ padicValNat 7 x) h2
        norm_num at h3
      exact Or.inl (swap_general
        x (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 7 ^ padicValNat 7 x * 13)
        (2 ^ (padicValNat 2 x + 2) * 3 ^ (padicValNat 3 x + 1) *
          7 ^ padicValNat 7 x)
        C hxC hx hcB hcT hphi hne)
  · -- 7-free branch: pv7 = 0; F3 (c=1) or F11 (c >= 2)
    have hnot1 : ¬ (1 ≤ padicValNat 7 x) :=
      (padicValNat_dvd_iff_le (p := 7) hx0).not.mp h7
    have hpv7 : padicValNat 7 x = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot1))
    by_cases h9 : 9 ∣ x
    · -- c >= 2: F11 (unified a >= 2; absorbs G6/F10a/F10b)
      have hc2 : 2 ≤ padicValNat 3 x :=
        (padicValNat_dvd_iff_le (p := 3) hx0).mp (show 3 ^ 2 ∣ x from h9)
      simp only [hpv7, pow_zero, mul_one] at hxC hcB
      have hphi := phi_f11 (padicValNat 2 x) (padicValNat 3 x)
        (padicValNat 13 x) ha2 hc2 he1
      have h7C' : ¬ 7 ∣ C := fun h => h7 (dvd_trans h hCx)
      have hcT : Nat.Coprime
          (2 ^ (padicValNat 2 x - 1) * 3 ^ (padicValNat 3 x - 1) * 7 *
            13 ^ padicValNat 13 x) C :=
        Nat.Coprime.mul_left
          (Nat.Coprime.mul_left
            (Nat.Coprime.mul_left
              (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
              (((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3C).pow_left _))
            ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C'))
          (((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C).pow_left _)
      have hne : 2 ^ (padicValNat 2 x - 1) * 3 ^ (padicValNat 3 x - 1) * 7 *
          13 ^ padicValNat 13 x
          ≠ 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 13 ^ padicValNat 13 x := by
        intro h
        have e1 : (2 : ℕ) ^ padicValNat 2 x =
            2 ^ (padicValNat 2 x - 1) * 2 := by
          rw [← Nat.sub_add_cancel (Nat.le_of_succ_le ha2), pow_add]
          norm_num
        have e2 : (3 : ℕ) ^ padicValNat 3 x =
            3 ^ (padicValNat 3 x - 1) * 3 := by
          rw [← Nat.sub_add_cancel (Nat.le_of_succ_le hc2), pow_add]
          norm_num
        rw [e1, e2] at h
        have h2 : (2 ^ (padicValNat 2 x - 1) * 3 ^ (padicValNat 3 x - 1) *
            13 ^ padicValNat 13 x) * 7
            = (2 ^ (padicValNat 2 x - 1) * 3 ^ (padicValNat 3 x - 1) *
              13 ^ padicValNat 13 x) * 6 := by
          have := h
          ring_nf at this ⊢
          exact this
        have h3 := Nat.mul_left_cancel
          (by positivity :
            0 < 2 ^ (padicValNat 2 x - 1) * 3 ^ (padicValNat 3 x - 1) *
              13 ^ padicValNat 13 x) h2
        norm_num at h3
      exact Or.inl (swap_general
        x (2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x * 13 ^ padicValNat 13 x)
        (2 ^ (padicValNat 2 x - 1) * 3 ^ (padicValNat 3 x - 1) * 7 *
          13 ^ padicValNat 13 x)
        C hxC hx hcB hcT hphi hne)
    · -- c = 1: F3
      have hnot2 : ¬ (2 ≤ padicValNat 3 x) :=
        (padicValNat_dvd_iff_le (p := 3) hx0).not.mp h9
      have hpv3 : padicValNat 3 x = 1 :=
        Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot2)) hc1
      simp only [hpv7, hpv3, pow_zero, pow_one, mul_one] at hxC hcB
      have hphi := phi_f3 (padicValNat 2 x) (padicValNat 13 x) ha2 he1
      have hcT : Nat.Coprime
          (2 ^ (padicValNat 2 x + 1) * 13 ^ padicValNat 13 x) C :=
        Nat.Coprime.mul_left
          (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2C).pow_left _)
          (((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C).pow_left _)
      have hne : 2 ^ (padicValNat 2 x + 1) * 13 ^ padicValNat 13 x
          ≠ 2 ^ padicValNat 2 x * 3 * 13 ^ padicValNat 13 x := by
        intro h
        have e1 : (2 : ℕ) ^ (padicValNat 2 x + 1) =
            2 ^ padicValNat 2 x * 2 := pow_succ _ _
        rw [e1] at h
        have h2 : (2 ^ padicValNat 2 x * 13 ^ padicValNat 13 x) * 2
            = (2 ^ padicValNat 2 x * 13 ^ padicValNat 13 x) * 3 := by
          have := h
          ring_nf at this ⊢
          exact this
        have h3 := Nat.mul_left_cancel
          (by positivity : 0 < 2 ^ padicValNat 2 x * 13 ^ padicValNat 13 x) h2
        norm_num at h3
      exact Or.inl (swap_general
        x (2 ^ padicValNat 2 x * 3 * 13 ^ padicValNat 13 x)
        (2 ^ (padicValNat 2 x + 1) * 13 ^ padicValNat 13 x)
        C hxC hx hcB hcT hphi hne)

/-! ### The nine-disjunct residual and the wire -/

/-- HthirteenDeep7: the NINE-disjunct residual after the t405 kills.
Disjuncts 1-8 are HthirteenDeep6's 1-7 and 9 unchanged (R2corner is
GONE: it closes via G1). Disjunct 9 is R4'' - R4' sharpened: the 7-free
half closes via F3/F11, the 7|x half closes via G8/G9/G7 except the
(v2 = 2 ∨ v3 = 1) corner of the e = 3 world, which is the honest
residual. -/
def HthirteenDeep7 : Prop :=
  ∀ x : ℕ, 0 < x →
    (13 ^ 4 ∣ x
     ∨ 24337 ∣ x
     ∨ 157 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 157 ^ 2 ∣ x ∧ 342733 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 342733 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 1873 ∣ x
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ 13 ∣ x ∧ ¬ 13 ^ 2 ∣ x
       ∧ 157 ∣ x ∧ ¬ 157 ^ 2 ∣ x ∧ 1873 ∣ x ∧ 4 ∣ x
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ∣ x ∧ ¬ 157 ∣ x
       ∧ 4 ∣ x ∧ ¬ 8 ∣ x ∧ 3 ∣ x ∧ 27 ∣ x
     -- R4'': R4' sharpened - the (v2 = 2 ∨ v3 = 1) corner of the
     -- e = 3, 7|x world (every safe-prime twin is dead there)
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ^ 4 ∣ x ∧ 13 ^ 3 ∣ x
       ∧ 3 ∣ x ∧ ¬ 157 ∣ x ∧ 4 ∣ x ∧ 7 ∣ x ∧ (¬ 8 ∣ x ∨ ¬ 9 ∣ x)) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

set_option maxHeartbeats 800000 in
/-- THE NINE-SHRINK: HthirteenDeep7 implies HthirteenDeep6. R2corner
closes via swapR2corner (G1); R4' routes through swapR4 (the 7-split)
into the R4'' disjunct of HthirteenDeep7 when it lands in the dead
corner; everything else passes through. -/
theorem shrink13 (h : HthirteenDeep7) :
    OMA.R_oeis_a014197_R1_H2_R1_H2_R12.HthirteenDeep6 := by
  intro x hx hd
  rcases hd with h13qu | h24337 | h157sq | hc4 | hc5 | hc6
    | hR1 | hR2 | hR3 | hR4
  · exact h x hx (Or.inl h13qu)
  · exact h x hx (Or.inr (Or.inl h24337))
  · exact h x hx (Or.inr (Or.inr (Or.inl h157sq)))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inl hc4))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5)))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc6))))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl hR1)))))))
  · -- H6-R2 (R2corner): the G1 kill
    obtain ⟨_, _, h13qu', h13tu, h157, h157cu, h4, h3n, h49⟩ := hR2
    exact swapR2corner x hx h4 h49 h3n h13tu h13qu' h157 h157cu
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl hR3))))))))
  · -- H6-R4': route through the 7-split
    obtain ⟨h2sq, h24n, h13qu', h13, h3, h157n, h4⟩ := hR4
    rcases swapR4 x hx h4 h3 h13 h13qu' h157n with hy | ⟨h7, h13cu3, hor⟩
    · exact hy
    · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨h2sq, h24n, h13qu', h13cu3, h3,
          h157n, h4, h7, hor⟩))))))))

/-- The wire: HthirteenDeep7 upgrades R5's HthirteenDeep2 (via shrink13 +
R12's shrink + R11's thirteen8_of_deep5), which R5.main feeds together
with R3's Hdeep into the parent H2. -/
theorem main13 : HthirteenDeep7 →
    OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hdeep →
    OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  fun h7 hdeep =>
    OMA.R_oeis_a014197_R1_H2_R1_H2_R12.main12 (shrink13 h7) hdeep

end OMA.R_oeis_a014197_R1_H2_R1_H2_R13
