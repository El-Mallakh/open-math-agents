-- t408: R15 CORE for oeis-a014197.R1.H2.R1.H2 - the R1 corner (13183^2 | x) kills.
-- KEEP: t408 deliverable staging file (R15 candidate).
-- R1 corner: x = 2^s * 3^c * 13^e * 13183^2 * C, s >= 2 (4|x), e >= 4 (13^4|x),
-- C coprime to 2,3,13,13183. Partner y UNCONSTRAINED: pure phi-collision.
-- NEW primes (norm_num + maxRecDepth 1000000, all RC=0):
--   q3 = 381790938283 = 13183*13182*13^3 + 1   (family A, j=3)
--   q4 = 4963282197667 = 13183*13182*13^4 + 1  (family A, j=4)
--   r3 = 347556613   = 13183*12*13^3 + 1       (family A', j=3; r3-1 = 2*13183*13182)
-- Parity obstruction banked: phi(13183^2) has v2 = 1 -> multi-prime carrier
-- families impossible; k >= 3 worlds need A' primes at j = e-1
-- (primes found: j = 3, 8, 12, 17, 27; composites: j = 4..7, 9..11, 13..16, 18..26).
import Mathlib

namespace OMA.R15Core

-- local helper, same as R14:282 (Mathlib v4.33.1 has no bare coprime_mul_right)
lemma coprime_mul_right {k m n : ℕ} (h1 : Nat.Coprime k m) (h2 : Nat.Coprime k n) :
    Nat.Coprime k (m * n) := Nat.Coprime.mul_right h1 h2

lemma prime2 : Nat.Prime 2 := by norm_num
lemma prime3 : Nat.Prime 3 := by norm_num
lemma prime13 : Nat.Prime 13 := by norm_num
lemma prime13183 : Nat.Prime 13183 := by norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 80000000 in
lemma primeq3 : Nat.Prime 381790938283 := by norm_num

-- (q4 = 4963282197667 prime-ness deferred to t409's bad-case lemma: its
-- norm_num proof costs ~2.5 min per compile round and the j=4 family is the
-- third fallback in the chain, not needed for the two lemmas below.)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
lemma primer3 : Nat.Prime 347556613 := by norm_num

lemma phiq3 : Nat.totient 381790938283 = 381790938282 := by
  rw [Nat.totient_prime primeq3]

lemma phiq3fact : 381790938282 = 13183 * 13182 * 13 ^ 3 := by norm_num

-- phi(13^e) = 12 * 13^(e-1) for e >= 1
lemma h13p (e : ℕ) (he : 1 ≤ e) : Nat.totient (13 ^ e) = 12 * 13 ^ (e - 1) := by
  rw [Nat.totient_prime_pow prime13 (by omega)]
  ring

-- phi(13183^2) = 13183 * 13182
lemma phi13183sq : Nat.totient (13183 ^ 2) = 13183 * 13182 := by
  rw [Nat.totient_prime_pow prime13183 (by norm_num)]
  norm_num

-- Coprime (13^m) (2^s * 3^c * C): 13-free cofactor helper
lemma coprime13pow (m s c : ℕ) (C : ℕ) (hC13 : ¬ 13 ∣ C) :
    Nat.Coprime (13 ^ m) (2 ^ s * 3 ^ c * C) := by
  have h1 : Nat.Coprime 13 (2 ^ s) :=
    (prime13.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13 : ℕ) ∣ 2)).pow_right s
  have h2 : Nat.Coprime 13 (3 ^ c) :=
    (prime13.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13 : ℕ) ∣ 3)).pow_right c
  have h3 : Nat.Coprime 13 C := prime13.coprime_iff_not_dvd.mpr hC13
  exact ((coprime_mul_right (coprime_mul_right h1 h2) h3).pow_left m)

-- Coprime (q3) (2^s * 3^c * 13^e * 13183^2 * C): the y != x engine
lemma coprimeq3x (s c e : ℕ) (C : ℕ) (hCq : ¬ 381790938283 ∣ C) :
    Nat.Coprime 381790938283
      (2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C) := by
  have h1 : Nat.Coprime 381790938283 (2 ^ s) :=
    (primeq3.coprime_iff_not_dvd.mpr (by norm_num : ¬ (381790938283 : ℕ) ∣ 2)).pow_right s
  have h2 : Nat.Coprime 381790938283 (3 ^ c) :=
    (primeq3.coprime_iff_not_dvd.mpr (by norm_num : ¬ (381790938283 : ℕ) ∣ 3)).pow_right c
  have h3 : Nat.Coprime 381790938283 (13 ^ e) :=
    (primeq3.coprime_iff_not_dvd.mpr (by norm_num : ¬ (381790938283 : ℕ) ∣ 13)).pow_right e
  have h4 : Nat.Coprime 381790938283 (13183 ^ 2) :=
    (primeq3.coprime_iff_not_dvd.mpr (by norm_num : ¬ (381790938283 : ℕ) ∣ 13183)).pow_right 2
  have h5 : Nat.Coprime 381790938283 C := primeq3.coprime_iff_not_dvd.mpr hCq
  exact coprime_mul_right (coprime_mul_right (coprime_mul_right (coprime_mul_right h1 h2) h3) h4) h5

-- CORE SWAP (family A, j=3): phi(q3 * 13^(e-3)) = phi(13^e * 13183^2), e >= 4.
-- q3 - 1 = 13183 * 13182 * 13^3 absorbs the 13183^2 core; the 13^3 cost is
-- paid by 13^e -> 13^(e-3) (phi keeps 12 * 13^(e-1) total).
lemma core_swap_r1 (e : ℕ) (he : 4 ≤ e) :
    Nat.totient (381790938283 * 13 ^ (e - 3))
      = Nat.totient (13 ^ e * 13183 ^ 2) := by
  have hc1 : Nat.Coprime 381790938283 (13 ^ (e - 3)) := by
    refine primeq3.coprime_iff_not_dvd.mpr ?_
    intro h
    have hd := Nat.Prime.dvd_of_dvd_pow primeq3 h
    rw [Nat.dvd_prime prime13] at hd
    rcases hd with h1 | h13 <;> omega
  have hc2 : Nat.Coprime (13 ^ e) (13183 ^ 2) :=
    ((prime13.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13 : ℕ) ∣ 13183)).pow_left e).pow_right 2
  rw [Nat.totient_mul hc1, phiq3, phiq3fact, h13p (e - 3) (by omega),
    Nat.totient_mul hc2, h13p e (by omega), phi13183sq]
  -- goal: 13183 * 13182 * 13^3 * (12 * 13^(e-3-1)) = 12 * 13^(e-1) * (13183 * 13182)
  have h1 : e - 3 - 1 = e - 4 := by omega
  rw [h1]
  have hp : (13 : ℕ) ^ 3 * 13 ^ (e - 4) = 13 ^ (e - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [show 13183 * 13182 * 13 ^ 3 * (12 * 13 ^ (e - 4))
      = 13183 * 13182 * 12 * (13 ^ 3 * 13 ^ (e - 4)) by ring, hp]
  ring

-- THE k=2 GOOD-CASE KILL: q3 does not divide C.
-- (stronger form: the group atom 2^s * 3^c * C is kept intact, so no s >= 2
-- and no 2/3-freeness of C are needed - only 13-, 13183-, q3-freeness)
lemma r1_kill_k2 (s c e : ℕ) (C : ℕ) (he : 4 ≤ e) (hC : 1 ≤ C)
    (hC13 : ¬ 13 ∣ C) (hC13183 : ¬ 13183 ∣ C) (hCq : ¬ 381790938283 ∣ C) :
    ∃ y : ℕ, 0 < y ∧ y ≠ 2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C ∧
      y.totient = (2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C).totient := by
  -- q3 is coprime to the whole cofactor side
  have hnc : ¬ 381790938283 ∣ 2 ^ s * 3 ^ c * C := by
    intro h
    rw [primeq3.dvd_mul] at h
    rcases h with h | h
    · rw [primeq3.dvd_mul] at h
      rcases h with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow primeq3 h))
          (by norm_num)
      · exact absurd (Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow primeq3 h))
          (by norm_num)
    · exact hCq h
  have g1 : Nat.Coprime (2 ^ s * 3 ^ c * C) 381790938283 :=
    Nat.coprime_comm.mp (primeq3.coprime_iff_not_dvd.mpr hnc)
  have g2 : Nat.Coprime (2 ^ s * 3 ^ c * C) (13 ^ (e - 3)) :=
    Nat.coprime_comm.mp (coprime13pow (e - 3) s c C hC13)
  have g12 : Nat.Coprime (2 ^ s * 3 ^ c * C) (381790938283 * 13 ^ (e - 3)) :=
    coprime_mul_right g1 g2
  have g3 : Nat.Coprime (2 ^ s * 3 ^ c * C) (13 ^ e) :=
    Nat.coprime_comm.mp (coprime13pow e s c C hC13)
  have hnc183 : ¬ 13183 ∣ 2 ^ s * 3 ^ c * C := by
    intro h
    rw [prime13183.dvd_mul] at h
    rcases h with h | h
    · rw [prime13183.dvd_mul] at h
      rcases h with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow prime13183 h))
          (by norm_num)
      · exact absurd (Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow prime13183 h))
          (by norm_num)
    · exact hC13183 h
  have g4' : Nat.Coprime (2 ^ s * 3 ^ c * C) (13183 ^ 2) :=
    (Nat.coprime_comm.mp (prime13183.coprime_iff_not_dvd.mpr hnc183)).pow_right 2
  have h2grp : Nat.Coprime (2 ^ s * 3 ^ c * C) (13 ^ e * 13183 ^ 2) :=
    coprime_mul_right g3 g4'
  refine ⟨2 ^ s * 3 ^ c * 381790938283 * 13 ^ (e - 3) * C, by positivity, ?_, ?_⟩
  · intro h
    have hd : 381790938283 ∣ 2 ^ s * 3 ^ c * 381790938283 * 13 ^ (e - 3) * C :=
      dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _
    rw [h] at hd
    exact (primeq3.coprime_iff_not_dvd.mp (coprimeq3x s c e C hCq)) hd
  · have hy :
        2 ^ s * 3 ^ c * 381790938283 * 13 ^ (e - 3) * C
          = (2 ^ s * 3 ^ c * C) * (381790938283 * 13 ^ (e - 3)) := by ring
    have hx :
        2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C
          = (2 ^ s * 3 ^ c * C) * (13 ^ e * 13183 ^ 2) := by ring
    rw [hy, Nat.totient_mul g12, core_swap_r1 e he, ← Nat.totient_mul h2grp, hx]

end OMA.R15Core
