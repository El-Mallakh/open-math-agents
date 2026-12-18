-- t373: H1-step kit for oeis-a215486.R1.H2.R1.H2.R1.H1 (Lehmer's totient problem,
-- band 4 <= omega(n) <= 13). Step not openable yet (reduction PR lefttosolve2#316291
-- pending merge); this kit builds the reusable engines + proof skeleton.
--
-- MATHEMATICAL RECORD (exact rational arithmetic verified, see NOTES t373):
-- n squarefree odd composite, phi(n) | n-1, k := (n-1)/phi(n). Sieve (per prime
-- factor p of n): k * prod_{q | n, q != p} (q-1) == 1 (mod p).
-- BAND A (3 | n, 4 <= w <= 13): mod-3 sieve => no q == 1 (mod 3) among the other
--   factors => each q == 2 (mod 3) => q-1 == 1 => prod == 1 => k == 1 (mod 3).
--   Exact ratio: prod_{p|n} p/(p-1) <= 3.5281 (worst case {3,5,...,43}, 13 primes)
--   < 4 => k <= 3 => k = 1 => phi(n) = n-1 => n prime (w>=2 squarefree: phi<n-1) -- DEAD.
-- BAND B (3 not| n, w <= 6): exact ratio <= 1.9493 ({5,...,19}) < 2 => k = 1 -- DEAD.
-- BAND C (3 not| n, 7 <= w <= 13): exact ratio <= 2.4032 ({5,...,47}) < 3 => k <= 2;
--   k=1 dead; k=2 (n = 2phi(n)+1) is the stubborn literature band: ruled out by
--   Cohen-Hagis 1980 (omega >= 14 for any solution; NOT open access) -- accessible
--   route: BCF 2011 (open access, Eotvos PDF) style finite CRT case analysis, or
--   Renze's notebook (omega >= 15, not located). My same-class shortcut for the
--   5|n branch was FLAWED (the mod-5 sieve constrains only products, not single
--   classes) -- recorded so nobody re-derives it wrongly.
-- CORRECTION banked: 3-not|n omega=9 ratio is 2.1808 > 2 (NOT < 2 as first
-- estimated by hand); Band B ends at omega=6. omega=7 ratio 2.0380 > 2 already.

import Mathlib

namespace OMA.LehmerH1Kit

/-- Base product inequality: nonempty Finset of naturals >= 2: prod(p-1) <= prod(p) - 1. -/
lemma prod_pred_le {s : Finset ℕ} (hn : s.Nonempty) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, (p - 1)) ≤ (∏ p ∈ s, p) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hn; simp at hx
  | insert a s' ha ih =>
    have ha2 : 2 ≤ a := hs a (Finset.mem_insert_self a s')
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    by_cases hse : s' = ∅
    · subst hse; simp
    · have hs' : ∀ p ∈ s', 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hle : (∏ p ∈ s', (p - 1)) ≤ (∏ p ∈ s', p) - 1 :=
        ih (Finset.nonempty_iff_ne_empty.mpr hse) hs'
      calc (∏ p ∈ s', (p - 1)) * (a - 1)
          ≤ ((∏ p ∈ s', p) - 1) * (a - 1) := by gcongr
          _ ≤ (∏ p ∈ s', p) * a - 1 := by
            have hP1 : 1 ≤ ∏ p ∈ s', p := by positivity
            nlinarith

/-- Strict version: at least two elements. -/
lemma prod_pred_lt {s : Finset ℕ} (hs : ∀ p ∈ s, 2 ≤ p) (hc : 2 ≤ s.card) :
    (∏ p ∈ s, (p - 1)) < (∏ p ∈ s, p) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty] at hc; omega
  | insert a s' ha ih =>
    have ha2 : 2 ≤ a := hs a (Finset.mem_insert_self a s')
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    by_cases hse : s' = ∅
    · subst hse; simp at hc; omega
    · have hs' : ∀ p ∈ s', 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hle : (∏ p ∈ s', (p - 1)) ≤ (∏ p ∈ s', p) - 1 :=
        prod_pred_le (Finset.nonempty_iff_ne_empty.mpr hse) hs'
      calc (∏ p ∈ s', (p - 1)) * (a - 1)
          ≤ ((∏ p ∈ s', p) - 1) * (a - 1) := by gcongr
          _ < (∏ p ∈ s', p) * a - 1 := by
            have hP1 : 1 ≤ ∏ p ∈ s', p := by positivity
            nlinarith

/-- Squarefree totient product identity (SORRY; route: prod_factorization_eq_prod_primeFactors
    + Nat.totient_prime at each factor, multiplicativity over pairwise-coprime factors). -/
lemma totient_eq_prod_pred_of_squarefree {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
  sorry

/-- Squarefree n = product of its prime factors (SORRY; Mathlib squarefree route). -/
lemma prod_primeFactors_eq {n : ℕ} (hn : n ≠ 1) (hsq : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  sorry

/-- k=1 engine: phi(n) = n - 1 impossible for squarefree n with >= 2 prime factors. -/
lemma engine {n : ℕ} (hn : 2 ≤ n) (hsq : Squarefree n) (hc : 2 ≤ n.primeFactors.card)
    (he : Nat.totient n = n - 1) : False := by
  have hφ : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) :=
    totient_eq_prod_pred_of_squarefree (by omega) hsq
  have hprod : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq (by omega) hsq
  have hlt : ∏ p ∈ n.primeFactors, (p - 1) < n - 1 := by
    have h1 := prod_pred_lt (fun p hp => Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)) hc
    have h2 : (∏ p ∈ n.primeFactors, p) - 1 = n - 1 := by rw [hprod]
    omega
  omega

/-- H1 skeleton: 4 <= omega <= 13, odd squarefree composite => (n-1) % phi(n) != 0.
    Bands A, B complete modulo the sorry'd ingredients; Band C k=2 = Cohen-Hagis band. -/
lemma h1_skeleton (n : ℕ) (hn3 : 3 ≤ n) (ho : Odd n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (hc4 : 4 ≤ n.primeFactors.card) (hc13 : n.primeFactors.card ≤ 13) :
    (n - 1) % Nat.totient n ≠ 0 := by
  intro hmod
  have hdvd : Nat.totient n ∣ n - 1 := Nat.dvd_of_mod_eq_zero hmod
  have engine' : Nat.totient n = n - 1 → False := engine (by omega) hsq (by omega)
  obtain ⟨k, hk⟩ := hdvd
  have hφpos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  have kpos : 1 ≤ k := by
    by_contra h; push Not at h
    have : k = 0 := by omega
    subst this; simp at hk; omega
  by_cases h3 : 3 ∣ n
  · -- BAND A (3 | n)
    have sieved : k % 3 = 1 := by sorry -- mod-3 sieve (header record)
    have kbnd : n < 4 * Nat.totient n := by sorry -- exact ratio 3.5281 < 4 for 3|n, w<=13
    have klt4 : k < 4 := by
      by_contra hkc; push Not at hkc
      have h4 : 4 * Nat.totient n ≤ k * Nat.totient n := by gcongr
      have h5 : n - 1 ≥ 4 * Nat.totient n := by rw [hk, mul_comm]; exact h4
      omega
    have k1 : k = 1 := by omega
    exact engine' (by rw [hk, k1]; simp)
  · -- BANDS B/C (3 not| n)
    have kbnd3 : n < 3 * Nat.totient n := by sorry -- exact ratio 2.4032 < 3 for w<=13
    have klt3 : k < 3 := by
      by_contra hkc; push Not at hkc
      have h3' : 3 * Nat.totient n ≤ k * Nat.totient n := by gcongr
      have h5 : n - 1 ≥ 3 * Nat.totient n := by rw [hk, mul_comm]; exact h3'
      omega
    by_cases hc6 : n.primeFactors.card ≤ 6
    · -- BAND B (3 not| n, w <= 6)
      have kbnd2 : n < 2 * Nat.totient n := by sorry -- exact ratio 1.9493 < 2
      have klt2 : k < 2 := by
        by_contra hkc; push Not at hkc
        have h2' : 2 * Nat.totient n ≤ k * Nat.totient n := by gcongr
        have h5 : n - 1 ≥ 2 * Nat.totient n := by rw [hk, mul_comm]; exact h2'
        omega
      have k1 : k = 1 := by omega
      exact engine' (by rw [hk, k1]; simp)
    · -- BAND C (3 not| n, 7 <= w <= 13): k in {1,2}; k=1 dead; k=2 = literature band
      have : k = 1 ∨ k = 2 := by omega
      rcases this with h1 | h2
      · exact engine' (by rw [hk, h1]; simp)
      · -- k=2: n = 2*phi(n)+1 — ruled out by Cohen-Hagis 1980 (omega >= 14 for any
        -- solution); open-access route: BCF 2011 finite CRT case analysis. See header.
        sorry

end OMA.LehmerH1Kit
