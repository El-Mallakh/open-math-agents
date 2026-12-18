-- t374: Band-A mod-3 sieve for oeis-a215486.R1.H2.R1.H2.R1.H1
-- (Lehmer's totient problem, band 4 <= omega <= 13, 3 | n).
-- Claim: squarefree n, 3 | n, 3 <= n, n - 1 = k * phi(n)  ==>  k % 3 = 1.
-- With the exact ratio n/phi(n) <= 3.5281 < 4 (=> k <= 3) this forces k = 1,
-- and the kit's engine kills k = 1 (squarefree, omega >= 2 => phi < n - 1).
--
-- PROOF (math record):
-- 1. phi(n) = prod_{p|n} (p-1), prod_{p|n} p = n  (squarefree; Mathlib Euler
--    product formula + Nat.prod_primeFactors_of_squarefree).
-- 2. 3 | primeFactors; split both products at 3: phi(n) = 2 * P where
--    P = prod_{q | n, q != 3} (q - 1)   (Finset.mul_prod_erase).
-- 3. No q | n, q != 3 with q = 1 (mod 3): else 3 | q-1 | P | phi | n-1 while
--    3 | n, so 3 | n - (n-1) = 1 -- contradiction.
-- 4. q prime, q != 3 => q % 3 in {1,2}; step 3 kills 1, so every such
--    q = 2 (mod 3), i.e. q - 1 = 1 (mod 3); hence P = 1 (mod 3)
--    (prod_pred_mod3, Finset induction).
-- 5. 3 | n => n - 1 = 2 (mod 3). And n - 1 = k * phi = k * 2 * P = 2k (mod 3).
--    So 2k = 2 (mod 3) => k = 1 (mod 3).  QED.

import Mathlib

namespace OMA.LehmerBandA

/-- Product lemma: a Finset of naturals each = 2 (mod 3) has prod (q - 1) = 1 (mod 3). -/
lemma prod_pred_mod3 {s : Finset ℕ} (h : ∀ q ∈ s, q % 3 = 2) :
    (∏ q ∈ s, (q - 1)) ≡ 1 [MOD 3] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Nat.ModEq.refl 1
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha]
    have ha2 : a % 3 = 2 := h a (Finset.mem_insert_self a s')
    have h1 : (a - 1) ≡ 1 [MOD 3] := by
      show (a - 1) % 3 = 1 % 3
      norm_num
      omega
    have hP : (∏ q ∈ s', (q - 1)) ≡ 1 [MOD 3] :=
      ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have := Nat.ModEq.mul h1 hP
    simpa using this

/-- Band-A sieve: squarefree n with 3 | n, 3 <= n and n - 1 = k * phi(n)
    forces k = 1 (mod 3). -/
lemma bandA_sieve {n k : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n) (h3 : 3 ∣ n)
    (hk : n - 1 = k * Nat.totient n) : k % 3 = 1 := by
  -- totient = prod (p - 1) over primeFactors (squarefree; Mathlib Euler product)
  have hφ : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
      Nat.div_self (by omega : 0 < n), Nat.one_mul]
  -- 3 is a prime factor of n
  have h3mem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, h3, by omega⟩
  -- phi(n) = 2 * P with P = prod over primeFactors.erase 3
  have hφS : Nat.totient n = 2 * ∏ q ∈ n.primeFactors.erase 3, (q - 1) := by
    rw [hφ, ← Finset.mul_prod_erase n.primeFactors (fun p => p - 1) h3mem]
  -- every q | n with q != 3 is 2 (mod 3)
  have hclass : ∀ q ∈ n.primeFactors.erase 3, q % 3 = 2 := by
    intro q hq
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have hq3 : q ≠ 3 := Finset.ne_of_mem_erase hq
    have hq2 : q % 3 ≠ 0 := by
      intro hz
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero hz
      rcases hqP.eq_one_or_self_of_dvd 3 h3q with h | h <;> omega
    have hmod : q % 3 = 1 ∨ q % 3 = 2 := by
      have := Nat.mod_lt q (by norm_num : 0 < 3)
      omega
    rcases hmod with h1 | h2
    · -- q = 1 (mod 3) is impossible: 3 | q - 1 | P | phi | n - 1, but 3 | n
      have hq1 : (q - 1) % 3 = 0 := by omega
      have h3dvd : 3 ∣ q - 1 := Nat.dvd_of_mod_eq_zero hq1
      have h3dvdP : 3 ∣ ∏ x ∈ n.primeFactors.erase 3, (x - 1) :=
        dvd_trans h3dvd (Finset.dvd_prod_of_mem (fun x => x - 1) hq)
      have h3dvdφ : 3 ∣ Nat.totient n := by
        rw [hφS]
        obtain ⟨u, hu⟩ := h3dvdP
        exact ⟨2 * u, by rw [hu]; ring⟩
      obtain ⟨t, ht⟩ := h3dvdφ
      obtain ⟨a, ha⟩ := h3
      have hcontra : n - 1 = 3 * (k * t) := by rw [hk, ht]; ring
      omega
    · exact h2
  -- P = 1 (mod 3), so phi(n) = 2 (mod 3)
  have hPmodE : (∏ q ∈ n.primeFactors.erase 3, (q - 1)) ≡ 1 [MOD 3] :=
    prod_pred_mod3 hclass
  have hφE : Nat.totient n ≡ 2 [MOD 3] := by
    rw [hφS]
    have := Nat.ModEq.mul_left 2 hPmodE
    simpa using this
  -- n - 1 = k * phi(n) = 2 (mod 3), and n - 1 = 2 (mod 3) since 3 | n
  have hkE : k * Nat.totient n ≡ n - 1 [MOD 3] := by
    rw [hk]
  have hn1E : n - 1 ≡ 2 [MOD 3] := by
    have h0 : n % 3 = 0 := by
      obtain ⟨a, ha⟩ := h3
      omega
    show (n - 1) % 3 = 2 % 3
    norm_num
    omega
  -- chain: 2k = k*phi = n-1 = 2 (mod 3)
  have hfinal : k * 2 ≡ 2 [MOD 3] :=
    (Nat.ModEq.mul_left k hφE).symm.trans (hkE.trans hn1E)
  have hcong : (k * 2) % 3 = 2 % 3 := hfinal
  have hfinal' : (k * 2) % 3 = 2 := by
    rw [hcong]
  omega

end OMA.LehmerBandA
